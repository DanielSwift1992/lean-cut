import Lean
import LeanCut.Types
import LeanCut.Hash
import LeanCut.Semantic

open Lean Meta

namespace LeanCut.Kernel

/-- Canonicalize a `Level`, replacing bound universe parameter names with positional indices
    `#u0, #u1, ...` so renaming `universe u` to `universe v` yields an identical fingerprint. -/
private partial def canonicalLevelStr (lvlMap : Std.HashMap Name Nat) : Level → String
  | .zero => "0"
  | .succ l => s!"S({canonicalLevelStr lvlMap l})"
  | .max a b => s!"M({canonicalLevelStr lvlMap a},{canonicalLevelStr lvlMap b})"
  | .imax a b => s!"I({canonicalLevelStr lvlMap a},{canonicalLevelStr lvlMap b})"
  | .param n =>
    match lvlMap[n]? with
    | some idx => s!"#u{idx}"
    | none => s!"P({n})"
  | .mvar id => s!"mv({id.name})"

/-- Alpha-invariant, universe-parameter-invariant, DAG-memoized SHA-256 hash of a full kernel `Expr`.
    Linear in the number of distinct DAG subterms with ZERO tree-size truncation. -/
def hashExprDAG (e : Expr) (levelParams : List Name := []) : String := Id.run do
  let mut lvlMap : Std.HashMap Name Nat := {}
  let mut idx : Nat := 0
  for p in levelParams do
    lvlMap := lvlMap.insert p idx
    idx := idx + 1
  let rec go (e : Expr) (memo : Std.HashMap Expr String) : String × Std.HashMap Expr String :=
    match memo[e]? with
    | some h => (h, memo)
    | none =>
      let (h, memo1) := match e with
        | .mdata _ b => go b memo
        | .bvar i => (Hash.sha256 s!"B:{i}", memo)
        | .fvar id => (Hash.sha256 s!"FV:{id.name}", memo)
        | .mvar id => (Hash.sha256 s!"MV:{id.name}", memo)
        | .sort u => (Hash.sha256 s!"S:{canonicalLevelStr lvlMap u}", memo)
        | .const n us =>
          let uStr := String.intercalate "," (us.map (canonicalLevelStr lvlMap))
          (Hash.sha256 s!"C:{n}:[{uStr}]", memo)
        | .app f a =>
          let (hf, m1) := go f memo
          let (ha, m2) := go a m1
          (Hash.sha256 s!"A:{hf}:{ha}", m2)
        | .lam _ t b bi =>
          let (ht, m1) := go t memo
          let (hb, m2) := go b m1
          (Hash.sha256 s!"L:{reprStr bi}:{ht}:{hb}", m2)
        | .forallE _ t b bi =>
          let (ht, m1) := go t memo
          let (hb, m2) := go b m1
          (Hash.sha256 s!"F:{reprStr bi}:{ht}:{hb}", m2)
        | .letE _ t v b _ =>
          let (ht, m1) := go t memo
          let (hv, m2) := go v m1
          let (hb, m3) := go b m2
          (Hash.sha256 s!"Z:{ht}:{hv}:{hb}", m3)
        | .lit (.natVal n) => (Hash.sha256 s!"N:{n}", memo)
        | .lit (.strVal s) => (Hash.sha256 s!"T:{reprStr s}", memo)
        | .proj s i b =>
          let (hb, m1) := go b memo
          (Hash.sha256 s!"P:{s}:{i}:{hb}", m1)
      (h, memo1.insert e h)
  return (go e {}).1

/-- True when a type expression returns `Prop` after peeling all leading `∀` binders. -/
def returnsProp : Expr → Bool
  | .forallE _ _ b _ => returnsProp b
  | .mdata _ b => returnsProp b
  | .sort .zero => true
  | _ => false

/-- Extract all leading logical preconditions directly from a theorem's type `ty`
    (independent of whether the proof term is eta-contracted):
    - explicit `Prop` hypotheses `(h : P)` -> `h:Head`
    - non-typeclass implicit `Prop` hypotheses `{h : P}` -> `{h:Head}`
    - `Subtype` domain constraints `(x : {v // P v})` -> `x:Subtype(Head)` -/
partial def extractTypeExplicitPropPremises (ty : Expr) : MetaM (Array String) := do
  let rec loop (e : Expr) (acc : Array String) : MetaM (Array String) := do
    match e.consumeMData with
    | .forallE n d b bi =>
      let propFlag ← try isProp d catch _ => pure false
      let acc' ← do
        if propFlag then
          let head := match d.getAppFn.consumeMData with
            | .const cn _ => cn.toString
            | _ => ""
          if bi == .default then
            let lbl := if head.isEmpty then n.toString else s!"{n}:{displayName head}"
            pure (acc.push lbl)
          else if bi == .implicit || bi == .strictImplicit then
            let isCls := (← try isClass? d catch _ => pure none).isSome
            if !isCls then
              let lbl := if head.isEmpty then s!"\{{n}}" else s!"\{{n}:{displayName head}}"
              pure (acc.push lbl)
            else pure acc
          else pure acc
        else
          let dNorm ← try whnf d catch _ => pure d
          let d' := dNorm.consumeMData
          let isSubtype := match d'.getAppFn.consumeMData with
            | .const cn _ => cn == ``Subtype
            | _ => false
          if isSubtype then
            let predHead :=
              match d'.getAppArgs[1]? with
              | some pred =>
                let bodyExpr := match pred.consumeMData with
                  | .lam _ _ pb _ => pb.consumeMData
                  | other => other
                match bodyExpr.getAppFn.consumeMData with
                | .const cn _ => cn.toString
                | _ => ""
              | none => ""
            let lbl := if predHead.isEmpty then s!"{n}:Subtype" else s!"{n}:Subtype({displayName predHead})"
            pure (acc.push lbl)
          else pure acc
      withLocalDecl n bi d fun fvar =>
        loop (b.instantiate1 fvar) acc'
    | _ => pure acc
  loop ty #[]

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
    match ty.consumeMData with
    | .forallE n d b bi =>
      let propFlag ← try isProp d catch _ => pure false
      let explicitFlag := bi == .default
      let usedInType := b.hasLooseBVar 0
      match val.consumeMData with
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

private def isUnitLikeType (env : Environment) (ty : Expr) : Bool :=
  match ty.consumeMData.getAppFn.consumeMData with
  | .const cn _ =>
    cn == ``Unit || cn == ``PUnit ||
    match getStructureInfo? env cn with
    | some sinfo => sinfo.fieldNames.isEmpty
    | none => false
  | _ => false

partial def auditDef (name : Name) (modName : Name) (di : DefinitionVal) (env : Environment)
    (isTargetThmOrDef : Name → Bool) : MetaM DefAudit := do
  let isProj := env.isProjectionFn name
  let retIsProp := returnsProp di.type
  let rec loop (ty val : Expr) (bIdx expCnt liveExp : Nat) (sAcc : Array StructFieldAudit)
      : MetaM (Nat × Nat × Expr × Array StructFieldAudit) := do
    match ty.consumeMData with
    | .forallE n d b bi =>
      let isExp := bi == .default && !isUnitLikeType env d
      match val.consumeMData with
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
        pure (expCnt, liveExp, val, sAcc)
    | _ =>
      pure (expCnt, liveExp, val, sAcc)
  let (expCnt, liveExp, body, defStructAudits) ← loop di.type di.value 0 0 0 #[]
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
  let bodyHash := Hash.sha256 (hashExprDAG di.type di.levelParams ++ "::" ++ hashExprDAG di.value di.levelParams)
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
    canonicalBody := bodyHash
  }

private structure TrustLeakEntry where
  unsafeSet : Std.HashSet String := {}
  implSet : Std.HashSet String := {}
  extSet : Std.HashSet String := {}

/-- Memoized trust-leak computation over target constants (O(V + E) across all theorems).
    Also traverses `Compiler.getImplementedBy?` implementation targets when in target modules. -/
private def buildTrustLeakCache (env : Environment) (inTargetPred : Name → Bool)
    (targetNames : Array Name) : Std.HashMap Name TrustLeakEntry := Id.run do
  let mut cache : Std.HashMap Name TrustLeakEntry := {}
  -- Compute per-constant local leaks + immediate dependencies, then propagate to fixpoint
  let mut adj : Std.HashMap Name (Array Name) := {}
  for c in targetNames do
    let some ci := env.find? c | continue
    let mut entry : TrustLeakEntry := {}
    if ci.isUnsafe then
      entry := { entry with unsafeSet := entry.unsafeSet.insert c.toString }
    if let some implTarget := Compiler.getImplementedBy? env c then
      if !isCompilerCtorIdx env c then
        entry := { entry with implSet := entry.implSet.insert c.toString }
        -- Also inspect the implementation target directly
        if let some implCi := env.find? implTarget then
          if implCi.isUnsafe then
            entry := { entry with unsafeSet := entry.unsafeSet.insert implTarget.toString }
          if isExtern env implTarget && inTargetPred implTarget then
            entry := { entry with extSet := entry.extSet.insert implTarget.toString }
    if isExtern env c then
      entry := { entry with extSet := entry.extSet.insert c.toString }
    let mut nbrs : Array Name := #[]
    let mut seenN : Std.HashSet Name := {}
    let addRef := fun (nxt : Name) (acc : Array Name × Std.HashSet Name × TrustLeakEntry) =>
      let (na, sn, ent) := acc
      if sn.contains nxt then (na, sn, ent)
      else
        let sn' := sn.insert nxt
        if inTargetPred nxt then (na.push nxt, sn', ent)
        else
          -- External constant: check `isUnsafe` only (do not flag stdlib @[extern]/@[implemented_by])
          let ent' := match env.find? nxt with
            | some eci => if eci.isUnsafe then { ent with unsafeSet := ent.unsafeSet.insert nxt.toString } else ent
            | none => ent
          (na, sn', ent')
    let mut state := (nbrs, seenN, entry)
    for nxt in ci.type.getUsedConstants do
      state := addRef nxt state
    if let some v := ci.value? then
      for nxt in v.getUsedConstants do
        state := addRef nxt state
    if let some implTarget := Compiler.getImplementedBy? env c then
      if !isCompilerCtorIdx env c then
        state := addRef implTarget state
    nbrs := state.1
    entry := state.2.2
    cache := cache.insert c entry
    adj := adj.insert c nbrs

  -- Fixpoint propagation along target-internal edges
  let mut changed := true
  while changed do
    changed := false
    for c in targetNames do
      let mut cur := cache.getD c {}
      let u0 := cur.unsafeSet.size
      let i0 := cur.implSet.size
      let e0 := cur.extSet.size
      for nxt in adj.getD c #[] do
        let ne := cache.getD nxt {}
        for x in ne.unsafeSet.toList do cur := { cur with unsafeSet := cur.unsafeSet.insert x }
        for x in ne.implSet.toList do cur := { cur with implSet := cur.implSet.insert x }
        for x in ne.extSet.toList do cur := { cur with extSet := cur.extSet.insert x }
      if cur.unsafeSet.size > u0 || cur.implSet.size > i0 || cur.extSet.size > e0 then
        cache := cache.insert c cur
        changed := true
  return cache

private def lookupTrustLeaks (env : Environment) (cache : Std.HashMap Name TrustLeakEntry)
    (roots : Array Name) : Array String × Array String × Array String := Id.run do
  let mut uSet : Std.HashSet String := {}
  let mut iSet : Std.HashSet String := {}
  let mut eSet : Std.HashSet String := {}
  for c in roots do
    match cache[c]? with
    | some ent =>
      for x in ent.unsafeSet.toList do uSet := uSet.insert x
      for x in ent.implSet.toList do iSet := iSet.insert x
      for x in ent.extSet.toList do eSet := eSet.insert x
    | none =>
      if let some ci := env.find? c then
        if ci.isUnsafe then uSet := uSet.insert c.toString
  return (uSet.toList.toArray.qsort (· < ·), iSet.toList.toArray.qsort (· < ·), eSet.toList.toArray.qsort (· < ·))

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

/-- Extract all target theorems, definitions, opaques, and declared axioms from an already-loaded
    `Environment` in a single pass over `env.constants` (optionally including `map₂` for live
    in-module elaboration such as `#lean_cut_seam`). -/
def extractFromEnv (env : Environment) (targetPrefixes : Array Name)
    (includeMainModule : Bool := false) (runSemantic : Bool := true)
    (includeAux : Bool := false) : IO ExtractedKernel := do
  let matchesTarget (modName : Name) : Bool :=
    targetPrefixes.any fun p => p == modName || p.isPrefixOf modName

  let mut modMap : Std.HashMap Nat Name := {}
  for idx in [:env.header.moduleNames.size] do
    modMap := modMap.insert idx env.header.moduleNames[idx]!

  -- Single pass over `env.constants`: collect target items once (critical for Mathlib-scale envs!)
  let (targetEntries, targetNameSet, targetNonRecDefs, targetSmallPropDefs, targetAllPropDefs, targetThms)
      : Array (Name × Name × ConstantInfo) × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name := Id.run do
    let mut entries : Array (Name × Name × ConstantInfo) := #[]
    let mut nameSet : Std.HashSet Name := {}
    let mut defsSet : Std.HashSet Name := {}
    let mut smallPropSet : Std.HashSet Name := {}
    let mut allPropSet : Std.HashSet Name := {}
    let mut thmsSet : Std.HashSet Name := {}

    let addEntry := fun (name : Name) (modName : Name) (cinfo : ConstantInfo)
        (acc : Array (Name × Name × ConstantInfo) × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name × Std.HashSet Name) =>
      let (es, ns, ds, sp, ap, ts) := acc
      if isAuxName name || ns.contains name then acc
      else
        let es' := es.push (name, modName, cinfo)
        let ns' := ns.insert name
        match cinfo with
        | .defnInfo di =>
          if !di.value.getUsedConstants.contains name then
            let ds' := ds.insert name
            if returnsProp di.type then
              let (dagN, _, _) := measureExpr di.value
              let ap' := if dagN <= 256 then ap.insert name else ap
              let sp' := if dagN <= 64 then sp.insert name else sp
              (es', ns', ds', sp', ap', ts)
            else (es', ns', ds', sp, ap, ts)
          else (es', ns', ds, sp, ap, ts)
        | .thmInfo _ =>
          (es', ns', ds, sp, ap, ts.insert name)
        | _ => (es', ns', ds, sp, ap, ts)

    let mut st := (entries, nameSet, defsSet, smallPropSet, allPropSet, thmsSet)
    if includeMainModule then
      let mainMod := env.header.mainModule
      for (name, cinfo) in env.constants.map₂.toList do
        st := addEntry name mainMod cinfo st
    for (name, cinfo) in env.constants.map₁.toList do
      if isAuxName name then continue
      match env.getModuleIdxFor? name with
      | some modIdx =>
        match modMap[modIdx.toNat]? with
        | some modName =>
          if matchesTarget modName then
            st := addEntry name modName cinfo st
        | none => pure ()
      | none => pure ()
    return st

  let isTargetSmallPropDef (n : Name) : Bool := targetSmallPropDefs.contains n
  let isTargetThm (n : Name) : Bool := targetThms.contains n
  let isTargetThmOrDef (n : Name) : Bool := targetThms.contains n || targetNonRecDefs.contains n
  let inTargetPred (n : Name) : Bool := targetNameSet.contains n

  -- Build memoized O(V + E) trust-leak cache once across all target constants
  let targetNamesArr := targetEntries.map (·.1)
  let trustCache := buildTrustLeakCache env inTargetPred targetNamesArr

  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env := env }

  let action : CoreM (Array TheoremAudit × Array DefAudit × Array DefAudit × Array TheoremAudit × Nat) := do
    let mut thms : Array TheoremAudit := #[]
    let mut defs : Array DefAudit := #[]
    let mut opaques : Array DefAudit := #[]
    let mut axioms : Array TheoremAudit := #[]
    let mut rawCount : Nat := 0
    for (name, modName, cinfo) in targetEntries do
      match cinfo with
      | .thmInfo ti =>
        rawCount := rawCount + 1
        if !includeAux && isCompilerAuxStr name.toString then continue
        let (dagN, treeN, hot) := measureExpr ti.value
        let (binders, structAudits) ← (auditBinders name isTargetThm isTargetThmOrDef ti.type ti.value).run'
        let typeExpProps ← (extractTypeExplicitPropPremises ti.type).run'
        let unusedProps := binders.filterMap fun b =>
          if b.isProp && !b.usedInType && !b.usedInProof then some b.name else none
        let deadBindingProps := binders.filterMap fun b =>
          if b.isProp && !b.usedInType && !b.usedInProof && b.usedInProofRaw then some b.name else none
        let semRes ←
          if runSemantic && !typeExpProps.isEmpty then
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
        let (unsafeD, implD, extD) := lookupTrustLeaks env trustCache (tConsts ++ pConsts)
        let isInst ← try Lean.Meta.isInstance name catch _ => pure false
        let shortcutRes? ←
          if runSemantic && !axStrs.contains "sorryAx" && !semRes.vacuousPremises &&
             !semRes.tautologyGoal && !isInst && (dagN >= 40 || !axStrs.isEmpty) then
            LeanCut.Semantic.checkShortcutProofIO env name ti.levelParams ti.type dagN axStrs
          else
            pure none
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
          typeExplicitPropPremises := typeExpProps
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
          canonicalType := hashExprDAG ti.type ti.levelParams
          unsafeDeps := unsafeD
          implementedByDeps := implD
          externDeps := extD
          axioms := axStrs
          proofConsts := pConsts.map (·.toString)
          typeConsts := tConsts.map (·.toString)
          shortcutTactic := shortcutRes?.map (·.tactic)
          shortcutDag := match shortcutRes? with | some s => s.shortcutDag | none => 0
          shortcutDroppedAxioms := match shortcutRes? with | some s => s.droppedAxioms | none => #[]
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
        let opqHash := Hash.sha256 (hashExprDAG oi.type oi.levelParams ++ "::<opaque>")
        opaques := opaques.push {
          name := name.toString
          module := modName.toString
          kind := "opaque"
          isPropDef := returnsProp oi.type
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
          canonicalBody := opqHash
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
          typeExplicitPropPremises := #[]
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
          canonicalType := hashExprDAG ai.type ai.levelParams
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
  extractFromEnv env targetPrefixes (includeMainModule := false) (runSemantic := runSemantic) (includeAux := includeAux)

end LeanCut.Kernel
