import Lean
import LeanCut.Types
import LeanCut.Semantic

open Lean Meta

namespace LeanCut.Kernel

/-- Alpha-invariant canonical serialization of a kernel `Expr` (erases binder names & mdata).
    Bounded by node budget so pathological huge terms never blow memory. -/
partial def canonicalExprString (e : Expr) (maxNodes : Nat := 4000) : String :=
  let rec go (e : Expr) : StateM Nat String := do
    let rem ← get
    if rem == 0 then return "…"
    set (rem - 1)
    match e with
    | .bvar i => pure s!"#{i}"
    | .fvar id => pure s!"f({id.name})"
    | .mvar id => pure s!"m({id.name})"
    | .sort u => pure s!"S({u})"
    | .const n us => pure s!"C({n},{us.map toString})"
    | .app f a => return s!"({← go f} {← go a})"
    | .lam _ t b bi => return s!"L({reprStr bi},{← go t},{← go b})"
    | .forallE _ t b bi => return s!"F({reprStr bi},{← go t},{← go b})"
    | .letE _ t v b _ => return s!"Z({← go t},{← go v},{← go b})"
    | .lit (.natVal n) => pure s!"N({n})"
    | .lit (.strVal s) => pure s!"T({reprStr s})"
    | .mdata _ b => go b
    | .proj s i b => return s!"P({s},{i},{← go b})"
  (go e).run' maxNodes

def exprHeadName (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => n.toString
  | .lam .. => "<lam>"
  | .forallE .. => "<forall>"
  | .letE .. => "<let>"
  | .proj s i _ => s!"{s}.#{i}"
  | .bvar _ => "<bvar>"
  | .fvar _ => "<fvar>"
  | .lit _ => "<lit>"
  | .sort _ => "<sort>"
  | _ => "<expr>"

/-- Count distinct Expr subterms (DAG nodes), unfolded tree size (capped at 10^9),
    and the highest-impact shared subterm causing SW10 blowup. -/
def measureExpr (e : Expr) : Nat × Nat × Option HotSubterm :=
  let cap : Nat := 1000000000
  let rec go (e : Expr) (memo : Std.HashMap Expr Nat) : Nat × Std.HashMap Expr Nat :=
    match memo[e]? with
    | some sz => (sz, memo)
    | none =>
      let (sz, memo) := match e with
        | .app f a =>
          let (s1, m1) := go f memo
          let (s2, m2) := go a m1
          (min cap (1 + s1 + s2), m2)
        | .lam _ t b _ =>
          let (s1, m1) := go t memo
          let (s2, m2) := go b m1
          (min cap (1 + s1 + s2), m2)
        | .forallE _ t b _ =>
          let (s1, m1) := go t memo
          let (s2, m2) := go b m1
          (min cap (1 + s1 + s2), m2)
        | .letE _ t v b _ =>
          let (s1, m1) := go t memo
          let (s2, m2) := go v m1
          let (s3, m3) := go b m2
          (min cap (1 + s1 + s2 + s3), m3)
        | .mdata _ b =>
          let (s1, m1) := go b memo
          (min cap (1 + s1), m1)
        | .proj _ _ b =>
          let (s1, m1) := go b memo
          (min cap (1 + s1), m1)
        | _ => (1, memo)
      (sz, memo.insert e sz)
  let (treeSz, memo) := go e {}
  let inc (m : Std.HashMap Expr Nat) (child : Expr) : Std.HashMap Expr Nat :=
    m.insert child (m.getD child 0 + 1)
  let parents : Std.HashMap Expr Nat := Id.run do
    let mut p : Std.HashMap Expr Nat := {}
    for (node, _) in memo.toList do
      match node with
      | .app f a => p := inc (inc p f) a
      | .lam _ t b _ => p := inc (inc p t) b
      | .forallE _ t b _ => p := inc (inc p t) b
      | .letE _ t v b _ => p := inc (inc (inc p t) v) b
      | .mdata _ b => p := inc p b
      | .proj _ _ b => p := inc p b
      | _ => pure ()
    return p
  let hot : Option HotSubterm := Id.run do
    let mut bestScore : Nat := 0
    let mut best : Option HotSubterm := none
    for (node, parCnt) in parents.toList do
      if parCnt >= 2 then
        let sz := memo.getD node 1
        if sz >= 15 then
          let score := (parCnt - 1) * sz
          if score > bestScore then
            bestScore := score
            best := some { head := exprHeadName node, subtreeNodes := sz, directParents := parCnt }
    return best
  (memo.size, treeSz, hot)

partial def hasLiveLooseBVarM (e : Expr) (idx : Nat) : StateM (Std.HashMap (Expr × Nat) Bool) Bool := do
  if !e.hasLooseBVar idx then
    return false
  let key := (e, idx)
  if let some res := (← get)[key]? then
    return res
  let res ← match e with
    | .bvar j => pure (j == idx)
    | .mdata _ b => hasLiveLooseBVarM b idx
    | .proj _ _ b => hasLiveLooseBVarM b idx
    | .lam _ t b _ => do
      if ← hasLiveLooseBVarM t idx then pure true
      else hasLiveLooseBVarM b (idx + 1)
    | .forallE _ t b _ => do
      if ← hasLiveLooseBVarM t idx then pure true
      else hasLiveLooseBVarM b (idx + 1)
    | .letE _ t v b _ => do
      let bodyUsesLet ← hasLiveLooseBVarM b 0
      if bodyUsesLet then
        if ← hasLiveLooseBVarM t idx then pure true
        else if ← hasLiveLooseBVarM v idx then pure true
        else hasLiveLooseBVarM b (idx + 1)
      else
        hasLiveLooseBVarM b (idx + 1)
    | .app f a => do
      match f.consumeMData with
      | .lam _ t inner _ =>
        let bodyUsesArg ← hasLiveLooseBVarM inner 0
        if bodyUsesArg then
          if ← hasLiveLooseBVarM t idx then pure true
          else if ← hasLiveLooseBVarM a idx then pure true
          else hasLiveLooseBVarM inner (idx + 1)
        else
          hasLiveLooseBVarM inner (idx + 1)
      | _ =>
        if ← hasLiveLooseBVarM f idx then pure true
        else hasLiveLooseBVarM a idx
    | _ => pure false
  modify fun m => m.insert key res
  return res

def hasLiveLooseBVar (e : Expr) (idx : Nat) : Bool :=
  (hasLiveLooseBVarM e idx).run' {}

def peelKLams (k : Nat) (e : Expr) : Option Expr :=
  match k with
  | 0 => some e
  | k' + 1 =>
    match e.consumeMData with
    | .lam _ _ b _ => peelKLams k' b
    | _ => none

private structure BinderUseState where
  visited : Std.HashSet (Expr × Nat)
  directUse : Bool
  forwarded : Std.HashSet String

partial def scanBinderUse (isTargetThm : Name → Bool) (e : Expr) (idx : Nat)
    : Bool × Array String :=
  let rec go (e : Expr) (idx : Nat) : StateM BinderUseState Unit := do
    if !e.hasLooseBVar idx then return
    if (← get).directUse then return
    let key := (e, idx)
    if (← get).visited.contains key then return
    modify fun s => { s with visited := s.visited.insert key }
    match e with
    | .bvar j =>
      if j == idx then
        modify fun s => { s with directUse := true }
    | .mdata _ b => go b idx
    | .proj _ _ b => go b idx
    | .lam _ t b _ =>
      go t idx
      go b (idx + 1)
    | .forallE _ t b _ =>
      go t idx
      go b (idx + 1)
    | .letE _ t v b _ =>
      if hasLiveLooseBVar b 0 then
        go t idx
        go v idx
        go b (idx + 1)
      else
        go b (idx + 1)
    | .app f a =>
      match f.consumeMData with
      | .lam _ t inner _ =>
        if hasLiveLooseBVar inner 0 then
          go t idx
          go a idx
          go inner (idx + 1)
        else
          go inner (idx + 1)
      | _ =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        match fn with
        | .const cname _ =>
          if isTargetThm cname then
            for argIdx in [:args.size] do
              let arg := args[argIdx]!
              if arg.consumeMData == .bvar idx then
                let tag := s!"{cname}#{argIdx}"
                modify fun s => { s with forwarded := s.forwarded.insert tag }
              else if arg.hasLooseBVar idx then
                go arg idx
            return
          go f idx
          go a idx
        | _ =>
          go f idx
          go a idx
    | _ => pure ()
  let initState : BinderUseState := { visited := {}, directUse := false, forwarded := {} }
  let (_, st) := (go e idx).run initState
  (st.directUse, st.forwarded.toList.toArray)

private structure FieldScanState where
  visited : Std.HashSet (Expr × Nat)
  usedFields : Array Bool
  escapedWhole : Bool
  forwarded : Std.HashSet String

partial def scanStructFields (env : Environment) (isTargetThm : Name → Bool)
    (structName : Name) (fieldNames : Array Name)
    (e : Expr) (idx : Nat) : Array Bool × Bool × Array String :=
  let numFields := fieldNames.size
  let projMap : Std.HashMap Name Nat := Id.run do
    let mut m : Std.HashMap Name Nat := {}
    for i in [:numFields] do
      if let some pfn := getProjFnForField? env structName fieldNames[i]! then
        m := m.insert pfn i
    return m
  let casesOnName := structName ++ `casesOn
  let recName := structName ++ `rec
  let rec go (e : Expr) (idx : Nat) : StateM FieldScanState Unit := do
    if !e.hasLooseBVar idx then return
    if (← get).escapedWhole then return
    let key := (e, idx)
    if (← get).visited.contains key then return
    modify fun s => { s with visited := s.visited.insert key }
    match e with
    | .bvar j =>
      if j == idx then
        modify fun s => { s with escapedWhole := true }
    | .mdata _ b => go b idx
    | .proj pStruct fIdx b =>
      if pStruct == structName && b.consumeMData == .bvar idx then
        if fIdx < numFields then
          modify fun s => { s with usedFields := s.usedFields.set! fIdx true }
        else
          modify fun s => { s with escapedWhole := true }
      else
        go b idx
    | .lam _ t b _ =>
      go t idx
      go b (idx + 1)
    | .forallE _ t b _ =>
      go t idx
      go b (idx + 1)
    | .letE _ t v b _ =>
      if hasLiveLooseBVar b 0 then
        go t idx
        go v idx
        go b (idx + 1)
      else
        go b (idx + 1)
    | .app f a =>
      match f.consumeMData with
      | .lam _ t inner _ =>
        if hasLiveLooseBVar inner 0 then
          go t idx
          go a idx
          go inner (idx + 1)
        else
          go inner (idx + 1)
      | _ =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        match fn with
        | .const cname _ =>
          if args.size > 0 && args.back!.consumeMData == .bvar idx then
            if let some fIdx := projMap[cname]? then
              for i in [:args.size - 1] do
                go args[i]! idx
              modify fun s => { s with usedFields := s.usedFields.set! fIdx true }
              return
          if cname == casesOnName && args.size >= 2 then
            let major := args[args.size - 2]!
            let minor := args[args.size - 1]!
            if major.consumeMData == .bvar idx then
              if let some body := peelKLams numFields minor then
                for i in [:args.size - 2] do
                  go args[i]! idx
                for fi in [:numFields] do
                  if hasLiveLooseBVar body (numFields - 1 - fi) then
                    modify fun s => { s with usedFields := s.usedFields.set! fi true }
                go body (idx + numFields)
                return
          if cname == recName && args.size >= 2 then
            let minor := args[args.size - 2]!
            let major := args[args.size - 1]!
            if major.consumeMData == .bvar idx then
              if let some body := peelKLams numFields minor then
                for i in [:args.size - 2] do
                  go args[i]! idx
                for fi in [:numFields] do
                  if hasLiveLooseBVar body (numFields - 1 - fi) then
                    modify fun s => { s with usedFields := s.usedFields.set! fi true }
                go body (idx + numFields)
                return
          if hasSubstr cname.toString "._proof_" then
            if let some (.thmInfo subTi) := env.find? cname then
              let mut ok := true
              for argIdx in [:args.size] do
                if args[argIdx]!.consumeMData == .bvar idx then
                  match peelKLams (argIdx + 1) subTi.value with
                  | some subBody =>
                    let (subUsed, subEsc, subFwd) := scanStructFields env isTargetThm structName fieldNames subBody 0
                    if subEsc then ok := false
                    for fi in [:numFields] do
                      if subUsed[fi]! then
                        modify fun s => { s with usedFields := s.usedFields.set! fi true }
                    for tag in subFwd do
                      modify fun s => { s with forwarded := s.forwarded.insert tag }
                  | none => ok := false
                else if args[argIdx]!.hasLooseBVar idx then
                  go args[argIdx]! idx
              if !ok then
                modify fun s => { s with escapedWhole := true }
              return
          if isTargetThm cname then
            for argIdx in [:args.size] do
              let arg := args[argIdx]!
              if arg.consumeMData == .bvar idx then
                let tag := s!"{cname}#{argIdx}"
                modify fun s => { s with forwarded := s.forwarded.insert tag }
              else if arg.hasLooseBVar idx then
                go arg idx
            return
          go f idx
          go a idx
        | _ =>
          go f idx
          go a idx
    | _ => pure ()
  let initState : FieldScanState := {
    visited := {}
    usedFields := Array.replicate numFields false
    escapedWhole := false
    forwarded := {}
  }
  let (_, st) := (go e idx).run initState
  (st.usedFields, st.escapedWhole, st.forwarded.toList.toArray)

partial def auditBinders (thmName : Name) (isTargetThm : Name → Bool)
    (isTargetThmOrDef : Name → Bool) (ty : Expr) (val : Expr)
    : MetaM (Array BinderAudit × Array StructFieldAudit) := do
  let env ← getEnv
  let rec loop (ty val : Expr) (bIdx : Nat) (bAcc : Array BinderAudit) (sAcc : Array StructFieldAudit)
      : MetaM (Array BinderAudit × Array StructFieldAudit) := do
    match ty with
    | .forallE n d b bi =>
      let propFlag ← try isProp d catch _ => pure false
      let explicitFlag := bi == .default
      let usedInType := b.hasLooseBVar 0
      match val with
      | .lam _ _ vb _ =>
        let usedInProofRaw := vb.hasLooseBVar 0
        let usedInProof := if usedInProofRaw then hasLiveLooseBVar vb 0 else false
        let (directUse, fwdEdges) :=
          if usedInProof && propFlag && !usedInType then
            scanBinderUse isTargetThm vb 0
          else
            (usedInProof, #[])
        let typeHeadStr := match d.getAppFn.consumeMData with
          | .const cn _ => cn.toString
          | _ => ""
        let entry : BinderAudit := {
          name := n.toString
          typeHead := typeHeadStr
          isProp := propFlag
          isExplicit := explicitFlag
          usedInType := usedInType
          usedInProof := usedInProof
          usedInProofRaw := usedInProofRaw
          directUseInProof := directUse
          forwardedTo := fwdEdges
        }
        let sAcc' := Id.run do
          if !propFlag && bi != .instImplicit then
            match d.getAppFn.consumeMData with
            | .const sName _ =>
              if !isClass env sName then
                if let some sinfo := getStructureInfo? env sName then
                  let isProjThm := sinfo.fieldNames.any fun fn => thmName == sName ++ fn
                  if sinfo.fieldNames.size >= 2 && !isProjThm then
                    let fNames := sinfo.fieldNames
                    let (usedProofFlags, escProof, fwdProof) := scanStructFields env isTargetThmOrDef sName fNames vb 0
                    let (usedTypeFlags, escType, _) := scanStructFields env (fun _ => false) sName fNames b 0
                    let mut allF : Array String := #[]
                    let mut usedP : Array String := #[]
                    let mut unusedP : Array String := #[]
                    let mut usedT : Array String := #[]
                    for i in [:fNames.size] do
                      let fn := fNames[i]!.toString
                      allF := allF.push fn
                      if usedProofFlags[i]! then usedP := usedP.push fn else unusedP := unusedP.push fn
                      if usedTypeFlags[i]! then usedT := usedT.push fn
                    return sAcc.push {
                      binderName := n.toString
                      binderIndex := bIdx
                      structName := sName.toString
                      allFields := allF
                      usedFieldsInProof := usedP
                      unusedFieldsInProof := unusedP
                      usedFieldsInType := usedT
                      escapedWholeInProof := escProof
                      escapedWholeInType := escType
                      forwardedTo := fwdProof
                    }
            | _ => pure ()
          return sAcc
        withLocalDecl n bi d fun fvar =>
          loop (b.instantiate1 fvar) (vb.instantiate1 fvar) (bIdx + 1) (bAcc.push entry) sAcc'
      | _ => pure (bAcc, sAcc)
    | _ => pure (bAcc, sAcc)
  loop ty val 0 #[] #[]

def isCompilerCtorIdx (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "ctorIdx" | .str p "toCtorIdx" =>
    match env.find? p with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

partial def auditDef (name : Name) (modName : Name) (di : DefinitionVal) (env : Environment)
    (isTargetThmOrDef : Name → Bool) : MetaM DefAudit := do
  let isProj := env.isProjectionFn name
  let rec loop (ty val : Expr) (bIdx expCnt liveExp : Nat) (sAcc : Array StructFieldAudit)
      : MetaM (Nat × Nat × Expr × Bool × Array StructFieldAudit) := do
    match ty with
    | .forallE n d b bi =>
      let isExp := bi == .default
      match val with
      | .lam _ _ vb _ =>
        let live := hasLiveLooseBVar vb 0
        let expCnt' := if isExp then expCnt + 1 else expCnt
        let liveExp' := if isExp && live then liveExp + 1 else liveExp
        let propFlag ← try isProp d catch _ => pure false
        let sAcc' := Id.run do
          if !isProj && !propFlag && bi != .instImplicit then
            match d.getAppFn.consumeMData with
            | .const sName _ =>
              if !isClass env sName then
                if let some sinfo := getStructureInfo? env sName then
                  if sinfo.fieldNames.size >= 2 then
                    let fNames := sinfo.fieldNames
                    let (usedFlags, escVal, fwdVal) := scanStructFields env isTargetThmOrDef sName fNames vb 0
                    let mut allF : Array String := #[]
                    let mut usedP : Array String := #[]
                    let mut unusedP : Array String := #[]
                    for i in [:fNames.size] do
                      let fn := fNames[i]!.toString
                      allF := allF.push fn
                      if usedFlags[i]! then usedP := usedP.push fn else unusedP := unusedP.push fn
                    return sAcc.push {
                      binderName := n.toString
                      binderIndex := bIdx
                      structName := sName.toString
                      allFields := allF
                      usedFieldsInProof := usedP
                      unusedFieldsInProof := unusedP
                      usedFieldsInType := #[]
                      escapedWholeInProof := escVal
                      escapedWholeInType := false
                      forwardedTo := fwdVal
                    }
            | _ => pure ()
          return sAcc
        withLocalDecl n bi d fun fvar =>
          loop (b.instantiate1 fvar) (vb.instantiate1 fvar) (bIdx + 1) expCnt' liveExp' sAcc'
      | _ =>
        let pFlag := ty.consumeMData == .sort .zero
        pure (expCnt, liveExp, val, pFlag, sAcc)
    | _ =>
      let pFlag := ty.consumeMData == .sort .zero
      pure (expCnt, liveExp, val, pFlag, sAcc)
  let (expCnt, liveExp, body, retIsProp, defStructAudits) ← loop di.type di.value 0 0 0 #[]
  let rec stripDead : Expr → Expr
    | .mdata _ b => stripDead b
    | x@(.letE _ _ _ b _) => if !hasLiveLooseBVar b 0 then stripDead b else x
    | x@(.app f _) =>
      match f.consumeMData with
      | .lam _ _ b _ => if !hasLiveLooseBVar b 0 then stripDead b else x
      | _ => x
    | x => x
  let core := stripDead body
  let isTrue := core == .const ``True []
  let isFalse := core == .const ``False []
  let isConstBody := (expCnt > 0 && liveExp == 0) || isTrue || isFalse
  let cinfo := env.find? name
  let isUns := match cinfo with | some ci => ci.isUnsafe | none => false
  let hasImpl := (Compiler.getImplementedBy? env name).isSome && !isCompilerCtorIdx env name
  let hasExt := isExtern env name
  pure {
    name := name.toString
    module := modName.toString
    kind := "def"
    isPropDef := retIsProp
    isProjFn := isProj
    explicitParamCount := expCnt
    liveExplicitParams := liveExp
    isConstTrue := isTrue
    isConstFalse := isFalse
    isConstantBody := isConstBody
    isUnsafe := isUns
    isOpaque := false
    hasImplementedBy := hasImpl
    hasExtern := hasExt
    structAudits := defStructAudits
    defConsts := di.value.getUsedConstants.map (·.toString)
    canonicalBody := canonicalExprString di.type ++ " := " ++ canonicalExprString di.value
  }

def scanTrustLeaks (env : Environment) (modMap : Std.HashMap Nat Name)
    (isTargetMod : Name → Bool) (roots : Array Name)
    : Array String × Array String × Array String := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  let mut unsafeArr : Array String := #[]
  let mut implArr : Array String := #[]
  let mut extArr : Array String := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    let some ci := env.find? c | continue
    let inTarget := match env.getModuleIdxFor? c with
      | some idx => match modMap[idx.toNat]? with | some mn => isTargetMod mn | none => false
      | none => false
    if ci.isUnsafe then
      unsafeArr := unsafeArr.push c.toString
    if inTarget then
      if (Compiler.getImplementedBy? env c).isSome && !isCompilerCtorIdx env c then
        implArr := implArr.push c.toString
      if isExtern env c then
        extArr := extArr.push c.toString
    if inTarget then
      for nxt in ci.type.getUsedConstants do
        if !visited.contains nxt then stack := stack.push nxt
      if let some v := ci.value? then
        for nxt in v.getUsedConstants do
          if !visited.contains nxt then stack := stack.push nxt
  return (unsafeArr, implArr, extArr)

def isAuxName (n : Name) : Bool :=
  let s := n.toString
  let userPriv := isPrivateName n
  (n.isInternal && !userPriv) ||
  hasSubstr s "._" ||
  s.endsWith ".rec" ||
  s.endsWith ".recOn" ||
  s.endsWith ".casesOn" ||
  s.endsWith ".noConfusion" ||
  s.endsWith ".noConfusionType" ||
  s.endsWith ".below" ||
  s.endsWith ".ibelow" ||
  s.endsWith ".brecOn" ||
  s.endsWith ".binductionOn" ||
  s.endsWith ".inj" ||
  s.endsWith ".injEq" ||
  s.endsWith ".sizeOf_spec" ||
  s.endsWith ".eq_def" ||
  s.endsWith ".ctorIdx" ||
  s.endsWith ".toCtorIdx" ||
  s.endsWith ".congr_simp" ||
  hasSubstr s ".match_" ||
  hasSubstr s ".proof_"

private def isDigits (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

def isCompilerAuxStr (name : String) : Bool :=
  if hasSubstr name "._" then true
  else
    let last := (name.splitOn ".").getLastD ""
    last == "eq_unfold" ||
    last == "induct" ||
    last == "induct_unfolding" ||
    last == "fun_cases" ||
    last == "fun_cases_unfolding" ||
    last == "congr_simp" ||
    (last.startsWith "eq_" && isDigits (dropStr last 3)) ||
    (last.startsWith "match_" && isDigits (dropStr last 6)) ||
    (last.startsWith "proof_" && isDigits (dropStr last 6))

partial def isTrivialExpr (e : Expr) : Bool :=
  let rec strip : Expr → Expr
    | .lam _ _ b _ => strip b
    | .mdata _ b => strip b
    | x@(.letE _ _ _ b _) => if !hasLiveLooseBVar b 0 then strip b else x
    | x@(.app f _) =>
      match f.consumeMData with
      | .lam _ _ b _ => if !hasLiveLooseBVar b 0 then strip b else x
      | _ => x
    | x => x
  let core := strip e
  let fn := core.getAppFn
  match fn with
  | .const n _ =>
    n == ``Eq.refl || n == ``rfl || n == ``True.intro || n == ``HEq.refl || n == ``Iff.rfl
  | _ => false

partial def isSelfIdentityGoal (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => isSelfIdentityGoal b
  | x =>
    let fn := x.getAppFn.consumeMData
    let args := x.getAppArgs
    match fn with
    | .const n _ =>
      if n == ``True then true
      else if n == ``Eq && args.size == 3 then
        args[1]!.consumeMData == args[2]!.consumeMData
      else if n == ``Iff && args.size == 2 then
        args[0]!.consumeMData == args[1]!.consumeMData
      else if n == ``HEq && args.size == 4 then
        args[1]!.consumeMData == args[3]!.consumeMData
      else false
    | _ => false

structure ExtractedKernel where
  env : Environment
  targetPropDefs : Std.HashSet Name
  theorems : Array TheoremAudit
  defs : Array DefAudit
  opaques : Array DefAudit
  declaredAxioms : Array TheoremAudit
  rawItemCount : Nat

/-- Resolve `LEAN_PATH` for `--project DIR` (via `lake env printenv LEAN_PATH` when a Lakefile
    exists and `!noLake`), then initialize Lean's search path. -/
def initTargetSearchPath (projectDir : Option System.FilePath) (explicitLeanPath : Option String)
    (noLake : Bool) : IO Unit := do
  let mut extraPaths : SearchPath := []
  if let some lp := explicitLeanPath then
    extraPaths := extraPaths ++ System.SearchPath.parse lp
  else if let some dir := projectDir then
    let hasLakeToml ← (dir / "lakefile.toml").pathExists
    let hasLakeLean ← (dir / "lakefile.lean").pathExists
    if !noLake && (hasLakeToml || hasLakeLean) then
      let out ← IO.Process.output {
        cmd := "lake"
        args := #["env", "printenv", "LEAN_PATH"]
        cwd := some dir
      }
      if out.exitCode == 0 then
        extraPaths := extraPaths ++ System.SearchPath.parse (trimStr out.stdout)
    else
      extraPaths := extraPaths ++ [dir]
  initSearchPath (← findSysroot) extraPaths

/-- Import compiled `.olean` modules and extract all target theorems, definitions,
    opaques, and declared axioms directly in-process. -/
unsafe def extractModules (modules : Array String) (runSemantic : Bool := true)
    (includeAux : Bool := false) : IO ExtractedKernel := do
  if modules.isEmpty then
    throw <| IO.userError "No Lean modules specified."
  enableInitializersExecution
  let imports := modules.map fun m => { module := m.toName, importAll := true : Import }
  let env ← importModules imports {} (loadExts := true)
  let targetPrefixes := modules.map fun m => m.toName

  let matchesTarget (modName : Name) : Bool :=
    targetPrefixes.any fun p => p == modName || p.isPrefixOf modName

  let mut modMap : Std.HashMap Nat Name := {}
  for idx in [:env.header.moduleNames.size] do
    modMap := modMap.insert idx env.header.moduleNames[idx]!

  let (targetNonRecDefs, targetSmallPropDefs, targetAllPropDefs, targetThms)
      : Std.HashSet Name × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name := Id.run do
    let rec returnsProp : Expr → Bool
      | .forallE _ _ b _ => returnsProp b
      | .mdata _ b => returnsProp b
      | .sort .zero => true
      | _ => false
    let mut defsSet : Std.HashSet Name := {}
    let mut smallPropSet : Std.HashSet Name := {}
    let mut allPropSet : Std.HashSet Name := {}
    let mut thmsSet : Std.HashSet Name := {}
    for (name, cinfo) in env.constants.map₁.toList do
      if isAuxName name then continue
      match env.getModuleIdxFor? name with
      | some modIdx =>
        match modMap[modIdx.toNat]? with
        | some modName =>
          if matchesTarget modName then
            match cinfo with
            | .defnInfo di =>
              if !di.value.getUsedConstants.contains name then
                defsSet := defsSet.insert name
                if returnsProp di.type then
                  let (dagN, _, _) := measureExpr di.value
                  if dagN <= 256 then
                    allPropSet := allPropSet.insert name
                  if dagN <= 64 then
                    smallPropSet := smallPropSet.insert name
            | .thmInfo _ =>
              thmsSet := thmsSet.insert name
            | _ => pure ()
        | none => pure ()
      | none => pure ()
    return (defsSet, smallPropSet, allPropSet, thmsSet)

  let isTargetSmallPropDef (n : Name) : Bool := targetSmallPropDefs.contains n
  let isTargetThm (n : Name) : Bool := targetThms.contains n
  let isTargetThmOrDef (n : Name) : Bool := targetThms.contains n || targetNonRecDefs.contains n

  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env := env }

  let action : CoreM (Array TheoremAudit × Array DefAudit × Array DefAudit × Array TheoremAudit × Nat) := do
    let mut thms : Array TheoremAudit := #[]
    let mut defs : Array DefAudit := #[]
    let mut opaques : Array DefAudit := #[]
    let mut axioms : Array TheoremAudit := #[]
    let mut rawCount : Nat := 0
    for (name, cinfo) in env.constants.map₁.toList do
      if isAuxName name then continue
      let some modIdx := env.getModuleIdxFor? name | continue
      let some modName := modMap[modIdx.toNat]? | continue
      if !matchesTarget modName then continue
      match cinfo with
      | .thmInfo ti =>
        rawCount := rawCount + 1
        if !includeAux && isCompilerAuxStr name.toString then continue
        let (dagN, treeN, hot) := measureExpr ti.value
        let (binders, structAudits) ← (auditBinders name isTargetThm isTargetThmOrDef ti.type ti.value).run'
        let unusedProps := binders.filterMap fun b =>
          if b.isProp && !b.usedInType && !b.usedInProof then some b.name else none
        let deadBindingProps := binders.filterMap fun b =>
          if b.isProp && !b.usedInType && !b.usedInProof && b.usedInProofRaw then some b.name else none
        let semRes ←
          if runSemantic && binders.any (fun b => b.isProp && b.isExplicit) then
            LeanCut.Semantic.runSemanticCutIO env ti.type isTargetSmallPropDef binders unusedProps
          else
            pure ({} : LeanCut.Semantic.SemanticCutResult)
        let pConsts := ti.value.getUsedConstants
        let tConsts := ti.type.getUsedConstants
        let usesFalse := pConsts.any fun c =>
          c == ``False.elim || c == ``False.rec || c == ``absurd || c == ``Empty.elim
        let usesDec := pConsts.any fun c =>
          c == ``of_decide_eq_true || c == ``of_decide_eq_false || hasSubstr c.toString "decide"
        let axArr ← try Lean.collectAxioms name catch _ => pure #[]
        let axStrs := axArr.map (·.toString)
        let usesNative := axStrs.any fun a =>
          a == "Lean.ofReduceBool" || a == "Lean.trustCompiler" ||
          hasSubstr a "._native.native_decide." || hasSubstr a "._native.bv_decide."
        let (unsafeD, implD, extD) := scanTrustLeaks env modMap matchesTarget (tConsts ++ pConsts)
        let isInst ← try Lean.Meta.isInstance name catch _ => pure false
        let (startLine, endLine) ← match ← Lean.findDeclarationRanges? name with
          | some dr => pure (some dr.range.pos.line, some dr.range.endPos.line)
          | none => pure (none, none)
        thms := thms.push {
          name := name.toString
          module := modName.toString
          kind := "thm"
          isInstance := isInst
          isSelfIdentityGoal := !env.isProjectionFn name && isSelfIdentityGoal ti.type
          declStartLine := startLine
          declEndLine := endLine
          dagNodes := dagN
          treeNodes := treeN
          hotSubterm := hot
          binders := binders
          unusedPropBinders := unusedProps
          deadBindingPropBinders := deadBindingProps
          redundantPropBinders := semRes.redundantPropBinders
          jointlyDroppablePropBinders := semRes.jointlyDroppablePropBinders
          minimalPremiseCore := semRes.minimalPremiseCore
          vc111Overlap := semRes.vc111Overlap
          structAudits := structAudits
          usesFalseElim := usesFalse
          usesDecide := usesDec
          usesNativeDecide := usesNative
          isTrivialBody := isTrivialExpr ti.value
          vacuousPremises := semRes.vacuousPremises
          vacuousCore := semRes.vacuousCore
          tautologyGoal := semRes.tautologyGoal
          canonicalType := canonicalExprString ti.type
          unsafeDeps := unsafeD
          implementedByDeps := implD
          externDeps := extD
          axioms := axStrs
          proofConsts := pConsts.map (·.toString)
          typeConsts := tConsts.map (·.toString)
        }
      | .defnInfo di =>
        rawCount := rawCount + 1
        if !includeAux && isCompilerAuxStr name.toString then continue
        let defObj ← (auditDef name modName di env isTargetThmOrDef).run'
        defs := defs.push defObj
      | .opaqueInfo oi =>
        rawCount := rawCount + 1
        if !includeAux && isCompilerAuxStr name.toString then continue
        let hasImpl := (Compiler.getImplementedBy? env name).isSome && !isCompilerCtorIdx env name
        let hasExt := isExtern env name
        opaques := opaques.push {
          name := name.toString
          module := modName.toString
          kind := "opaque"
          isPropDef := false
          isProjFn := false
          explicitParamCount := 0
          liveExplicitParams := 0
          isConstTrue := false
          isConstFalse := false
          isConstantBody := false
          isUnsafe := oi.isUnsafe
          isOpaque := true
          hasImplementedBy := hasImpl
          hasExtern := hasExt
          structAudits := #[]
          defConsts := oi.value.getUsedConstants.map (·.toString)
          canonicalBody := canonicalExprString oi.type ++ " := <opaque>"
        }
      | .axiomInfo ai =>
        rawCount := rawCount + 1
        if !includeAux && isCompilerAuxStr name.toString then continue
        let tConsts := ai.type.getUsedConstants
        axioms := axioms.push {
          name := name.toString
          module := modName.toString
          kind := "axiom"
          isInstance := false
          isSelfIdentityGoal := false
          dagNodes := 1
          treeNodes := 1
          hotSubterm := none
          binders := #[]
          unusedPropBinders := #[]
          deadBindingPropBinders := #[]
          redundantPropBinders := #[]
          jointlyDroppablePropBinders := #[]
          minimalPremiseCore := #[]
          vc111Overlap := false
          structAudits := #[]
          usesFalseElim := false
          usesDecide := false
          usesNativeDecide := false
          isTrivialBody := false
          vacuousPremises := false
          vacuousCore := #[]
          tautologyGoal := false
          canonicalType := canonicalExprString ai.type
          unsafeDeps := #[]
          implementedByDeps := #[]
          externDeps := #[]
          axioms := #[name.toString]
          proofConsts := #[]
          typeConsts := tConsts.map (·.toString)
        }
      | _ => continue
    return (thms, defs, opaques, axioms, rawCount)

  match ← (action.run ctx state).toIO' with
  | .ok ((thms, defs, opaques, axioms, rawCount), _) =>
    return {
      env := env
      targetPropDefs := targetAllPropDefs
      theorems := thms
      defs := defs
      opaques := opaques
      declaredAxioms := axioms
      rawItemCount := rawCount
    }
  | .error e =>
    throw <| IO.userError s!"[lean-cut] CoreM error: {← e.toMessageData.toString}"

end LeanCut.Kernel
