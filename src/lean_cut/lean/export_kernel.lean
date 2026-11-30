import Lean

open Lean Meta

structure BinderAudit where
  name : String
  typeHead : String
  isProp : Bool
  isExplicit : Bool
  usedInType : Bool
  usedInProof : Bool
  usedInProofRaw : Bool
  directUseInProof : Bool
  forwardedTo : Array String
  deriving ToJson, Inhabited

structure StructFieldAudit where
  binderName : String
  binderIndex : Nat
  structName : String
  allFields : Array String
  usedFieldsInProof : Array String
  unusedFieldsInProof : Array String
  usedFieldsInType : Array String
  escapedWholeInProof : Bool
  escapedWholeInType : Bool
  forwardedTo : Array String
  deriving ToJson

structure HotSubterm where
  head : String
  subtreeNodes : Nat
  directParents : Nat
  deriving ToJson

structure DefAudit where
  name : String
  module : String
  kind : String
  isPropDef : Bool
  isProjFn : Bool
  explicitParamCount : Nat
  liveExplicitParams : Nat
  isConstTrue : Bool
  isConstFalse : Bool
  isConstantBody : Bool
  isUnsafe : Bool
  isOpaque : Bool
  hasImplementedBy : Bool
  hasExtern : Bool
  structAudits : Array StructFieldAudit
  defConsts : Array String
  canonicalBody : String
  deriving ToJson

structure TheoremAudit where
  name : String
  module : String
  kind : String
  isInstance : Bool
  isSelfIdentityGoal : Bool
  dagNodes : Nat
  treeNodes : Nat
  hotSubterm : Option HotSubterm
  binders : Array BinderAudit
  unusedPropBinders : Array String
  deadBindingPropBinders : Array String
  redundantPropBinders : Array String
  jointlyDroppablePropBinders : Array String
  minimalPremiseCore : Array String
  vc111Overlap : Bool
  structAudits : Array StructFieldAudit
  usesFalseElim : Bool
  usesDecide : Bool
  usesNativeDecide : Bool
  isTrivialBody : Bool
  vacuousPremises : Bool
  vacuousCore : Array String
  tautologyGoal : Bool
  canonicalType : String
  unsafeDeps : Array String
  implementedByDeps : Array String
  externDeps : Array String
  axioms : Array String
  proofConsts : Array String
  typeConsts : Array String
  deriving ToJson

def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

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
  -- Count direct parent occurrences across unique DAG nodes to locate SW10 hotspots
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

/-- Liveness check for loose de Bruijn index `idx` in kernel Expr `e`.
    Ignores dead `letE` bindings and dead beta-redexes (`have _ := h; body` or transitive
    chains `have h1 := h; have _ := h1; body` whose result is never live in `body`).
    Memoized over `(Expr × Nat)` to stay linear in DAG size even on 100x blowup proofs. -/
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

/-- Strip `k` nested lambdas from `e`, returning `some body` if at least `k` lambdas exist. -/
def peelKLams (k : Nat) (e : Expr) : Option Expr :=
  match k with
  | 0 => some e
  | k' + 1 =>
    match e.consumeMData with
    | .lam _ _ b _ => peelKLams k' b
    | _ => none

structure BinderUseState where
  visited : Std.HashSet (Expr × Nat)
  directUse : Bool
  forwarded : Std.HashSet String

/-- Classify how `bvar idx` is used in proof expression `e` (pruning dead `let`/`have` chains):
    - `directUse := true` if `bvar idx` is used locally or passed to a non-target constant.
    - `forwarded` lists `"TargetThm#argIdx"` whenever `bvar idx` is passed verbatim as argument
      `argIdx` to a target-module theorem.
    Enables whole-graph transitive liveness fixpoint in `auditor.py` (U6/U9). -/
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

structure FieldScanState where
  visited : Std.HashSet (Expr × Nat)
  usedFields : Array Bool
  escapedWhole : Bool
  forwarded : Std.HashSet String

/-- Sound kernel-level field projection analysis for a structure binder `bvar idx : structName`.
    Detects direct `.proj`, projection function calls (`S.field ... x`), `casesOn`/`rec`
    destructuring (`let ⟨f0, f1, ...⟩ := x; body`), `._proof_` helpers, and direct forwarding
    into target theorems (resolved transitively in `auditor.py`). If `x` escapes into any
    other unexpanded expression, conservatively sets `escapedWhole := true`. -/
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
          -- Case 1: Projection function `S.field ... x`
          if args.size > 0 && args.back!.consumeMData == .bvar idx then
            if let some fIdx := projMap[cname]? then
              for i in [:args.size - 1] do
                go args[i]! idx
              modify fun s => { s with usedFields := s.usedFields.set! fIdx true }
              return
          -- Case 2: `S.casesOn ... x (fun f0 ... f_{k-1} => body)`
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
          -- Case 3: `S.rec ... (fun f0 ... f_{k-1} => body) x`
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
          -- Case 4: Compiler-abstracted `._proof_` helper (e.g. generated by `omega`/`decide`)
          if hasSubstr cname.toString "._proof_" then
            if let some (.thmInfo subTi) := env.find? cname then
              let mut ok := true
              for argIdx in [:args.size] do
                if args[argIdx]!.consumeMData == .bvar idx then
                  -- Follow the `argIdx`-th lambda binder of `subTi.value`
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
          -- Case 5: Direct forwarding to a target-module theorem (resolved by graph fixpoint)
          if isTargetThm cname then
            for argIdx in [:args.size] do
              let arg := args[argIdx]!
              if arg.consumeMData == .bvar idx then
                let tag := s!"{cname}#{argIdx}"
                modify fun s => { s with forwarded := s.forwarded.insert tag }
              else if arg.hasLooseBVar idx then
                go arg idx
            return
          -- General constant application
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

/-- Walk top-level forallE binders of type paired with lambda binders of proof value.
    Checks live Prop usage, transitive forwarding edges, AND structure field projection usage (Level 2). -/
partial def auditBinders (thmName : Name) (isTargetThm : Name → Bool)
    (isTargetThmOrDef : Name → Bool) (ty : Expr) (val : Expr)
    : MetaM (Array BinderAudit × Array StructFieldAudit) := do
  let env ← getEnv
  let rec loop (ty val : Expr) (bIdx : Nat) (bAcc : Array BinderAudit) (sAcc : Array StructFieldAudit)
      : MetaM (Array BinderAudit × Array StructFieldAudit) := do
    match ty with
    | .forallE n d b bi =>
      let propFlag ← try
        isProp d
      catch _ =>
        pure false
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
        -- Level 2: Structure field projection audit on non-Prop, non-typeclass structures with >= 2 fields
        -- Skip auto-generated structure field accessor theorems (`thmName == sName ++ field`).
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
      | _ =>
        -- Proof term is eta-contracted: stop binder pairing conservatively (zero false positives)
        pure (bAcc, sAcc)
    | _ => pure (bAcc, sAcc)
  loop ty val 0 #[] #[]

/-- True for compiler-generated `<Inductive>.ctorIdx` / `<Inductive>.toCtorIdx`
    where `<Inductive>` is a genuine `inductInfo` in `env`. In Lean 4.36+, the
    compiler attaches `@[implemented_by]` to these automatically. -/
def isCompilerCtorIdx (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "ctorIdx" | .str p "toCtorIdx" =>
    match env.find? p with
    | some (.inductInfo _) => true
    | _ => false
  | _ => false

/-- Audit a target-module definition (`def`) for specification degeneracy (Level 1),
    projection-accessor classification, and structure field usage across def parameters (Level 2). -/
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

/-- Walk transitive constant dependencies of `roots` to detect `unsafe`, target-local
    `@[implemented_by]`, and target-local `@[extern]` trust-boundary leaks. -/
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
    -- Traverse further into target-module constants (and immediate type/value refs)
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

/-- Run a `MetaM Bool` check with clean state rollback. -/
def runIsolated (x : MetaM Bool) : MetaM Bool := do
  let saved ← saveState
  try
    let res ← x
    restoreState saved
    return res
  catch _ =>
    restoreState saved
    return false

/-- True when a theorem's conclusion (after stripping outer `∀` binders) is a literal
    syntactic self-identity: `True`, `e = e`, `e ↔ e`, or `HEq e e` (without unfolding).
    Catches broken `@[simp]` lemmas like `ForIn.forIn m init f = ForIn.forIn m init f`
    and blocks fake `evalFast x = evalFast x` boundary coverage. -/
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

/-- Fast syntactic filter: only invoke `omega` when the expanded theorem type mentions
    arithmetic, ordering, or boolean atoms. Prevents burning millions of heartbeats in
    pure separation-logic / algebraic libraries where `omega` cannot apply. -/
def hasArithSignal (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    c == ``Nat || c == ``Int || c == ``Fin || c == ``BitVec ||
    c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt ||
    c == ``HAdd.hAdd || c == ``HSub.hSub || c == ``HMul.hMul ||
    c == ``HDiv.hDiv || c == ``HMod.hMod || c == ``Nat.lt || c == ``Nat.le ||
    c == ``Int.lt || c == ``Int.le || c == ``Bool

/-- Try to close a goal in MetaM using fast, sound, kernel-checked procedures:
    `rfl`, `True.intro`, `contradiction`, `omega` (when `useOmega`), and closed `decide`. -/
def tryCloseGoal (mvarId : MVarId) (useOmega : Bool := true) : MetaM Bool := do
  if (← try mvarId.refl; pure true catch _ => pure false) then return true
  if (← try
    let ty ← mvarId.getType
    if ty.consumeMData == .const ``True [] then
      mvarId.assign (.const ``True.intro [])
      pure true
    else pure false
  catch _ => pure false) then return true
  if (← try withTransparency .reducible mvarId.contradiction; pure true catch _ => pure false) then return true
  if useOmega then
    if (← try
      mvarId.withContext do
        let ty ← instantiateMVars (← mvarId.getType)
        if ty.consumeMData == .const ``False [] then
          let lctx ← getLCtx
          let mut facts : List Expr := []
          for decl in lctx do
            if !decl.isImplementationDetail && (← isProp decl.type) then
              facts := decl.toExpr :: facts
          Elab.Tactic.Omega.omega facts mvarId
          pure true
        else
          match ← mvarId.byContra? with
          | none => pure true
          | some g =>
            let (_, g2) ← g.intro1
            g2.withContext do
              let lctx ← getLCtx
              let mut facts : List Expr := []
              for decl in lctx do
                if !decl.isImplementationDetail && (← isProp decl.type) then
                  facts := decl.toExpr :: facts
              Elab.Tactic.Omega.omega facts g2
              pure true
    catch _ => pure false) then return true
  if (← try
    mvarId.withContext do
      let ty ← instantiateMVars (← mvarId.getType)
      if !ty.hasFVar then
        let prf ← mkDecideProof ty
        mvarId.assign prf
        pure true
      else pure false
  catch _ => pure false) then return true
  return false

partial def isNegGoal (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => isNegGoal b
  | x =>
    match x.getAppFn.consumeMData with
    | .const n _ => n == ``False || n == ``Empty || n == ``PEmpty || n == ``Not
    | _ => false

def checkSemanticVacuous (expandedTy : Expr) (useOmega : Bool) : MetaM Bool := do
  runIsolated do
    forallTelescope expandedTy fun fvars body => do
      if isNegGoal body then return false
      let mut hasPropPremise := false
      for fv in fvars do
        let d ← fv.fvarId!.getDecl
        if d.binderInfo == .default && (← isProp d.type) then
          hasPropPremise := true
      if !hasPropPremise then return false
      let mvar ← mkFreshExprSyntheticOpaqueMVar (.const ``False [])
      if ← tryCloseGoal mvar.mvarId! useOmega then
        let prf ← mkLambdaFVars fvars (← instantiateMVars mvar)
        let _ ← check prf
        return true
      return false

def checkSemanticTautology (expandedTy : Expr) (useOmega : Bool) : MetaM Bool := do
  runIsolated do
    let goalInfo? ← forallTelescope expandedTy fun fvars body => do
      let mut nonPropFvars : Array Expr := #[]
      let mut propFvarIds : Array FVarId := #[]
      for fv in fvars do
        let d ← fv.fvarId!.getDecl
        if d.binderInfo == .default && (← isProp d.type) then
          propFvarIds := propFvarIds.push fv.fvarId!
        else
          nonPropFvars := nonPropFvars.push fv
      if propFvarIds.isEmpty then return none
      if propFvarIds.any (fun id => body.containsFVar id) then return none
      let lctx ← getLCtx
      for fv in nonPropFvars do
        let d := lctx.get! fv.fvarId!
        if propFvarIds.any (fun id => d.type.containsFVar id) then return none
      let goalTy ← mkForallFVars nonPropFvars body
      return some (goalTy, nonPropFvars.size)
    let some (goalTy, numIntros) := goalInfo? | return false
    withLCtx {} {} do
      let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
      let (_, mvar2) ← mvar.mvarId!.introNP numIntros
      if ← tryCloseGoal mvar2 useOmega then
        let prf ← instantiateMVars mvar
        let _ ← check prf
        return true
      return false

structure SemanticCutResult where
  vacuousPremises : Bool := false
  vacuousCore : Array String := #[]
  tautologyGoal : Bool := false
  redundantPropBinders : Array String := #[]
  jointlyDroppablePropBinders : Array String := #[]
  minimalPremiseCore : Array String := #[]
  vc111Overlap : Bool := false

/-- Check if dropping every telescope binder whose index is in `dropSet` still allows Lean's
    kernel to prove `False` (when `proveFalse = true`, for MUS vacuity core) or the theorem's
    conclusion (when `proveFalse = false`, for VC111 joint redundancy & minimal premise core). -/
def checkSubsetProves (expandedTy : Expr) (useOmega : Bool)
    (dropSet : Std.HashSet Nat) (proveFalse : Bool) : MetaM Bool := do
  runIsolated do
    let goalInfo? ← forallTelescope expandedTy fun fvars body => do
      let mut dropIds : Array FVarId := #[]
      for i in [:fvars.size] do
        if dropSet.contains i then
          dropIds := dropIds.push fvars[i]!.fvarId!
      if !proveFalse && dropIds.any (fun id => body.containsFVar id) then return none
      let lctx ← getLCtx
      let mut kept : Array Expr := #[]
      for i in [:fvars.size] do
        if dropSet.contains i then continue
        let fv := fvars[i]!
        let d := lctx.get! fv.fvarId!
        if dropIds.any (fun id => d.type.containsFVar id) then return none
        kept := kept.push fv
      let target := if proveFalse then .const ``False [] else body
      let goalTy ← mkForallFVars kept target
      return some (goalTy, kept.size)
    let some (goalTy, numIntros) := goalInfo? | return false
    withLCtx {} {} do
      let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
      let (_, mvar2) ← mvar.mvarId!.introNP numIntros
      if ← tryCloseGoal mvar2 useOmega then
        let prf ← instantiateMVars mvar
        let _ ← check prf
        return true
      return false

/-- Run semantic cut checks in isolated `CoreM` calls via `.toIO'` so per-theorem
    heartbeat limits are cleanly caught and never abort the main audit.
    Expands non-recursive target definitions ONCE per theorem and gates `omega` on
    arithmetic/order signals for 10x faster throughput on large algebraic libraries. -/
def runSemanticCutIO (env : Environment) (ty : Expr) (isTargetPropDef : Name → Bool)
    (binders : Array BinderAudit) (alreadyUnused : Array String)
    : IO SemanticCutResult := do
  let runOne (hb : Nat) (m : MetaM Bool) : IO Bool := do
    let initHb ← IO.getNumHeartbeats
    let ctx : Core.Context := {
      fileName := "<semantic>"
      fileMap := default
      maxHeartbeats := hb * 1000
      initHeartbeats := initHb
    }
    let st : Core.State := { env := env }
    match ← (m.run'.run ctx st).toIO' with
    | .ok (b, _) => pure b
    | .error _ => pure false
  -- Expand target non-recursive defs ONCE per theorem (skip if none appear in `ty`)
  let expandedTy : Expr ←
    if ty.getUsedConstants.any isTargetPropDef then
      let initHb ← IO.getNumHeartbeats
      let ctx : Core.Context := {
        fileName := "<expand>"
        fileMap := default
        maxHeartbeats := 2000 * 1000
        initHeartbeats := initHb
      }
      let st : Core.State := { env := env }
      match ← ((deltaExpand ty isTargetPropDef).run ctx st).toIO' with
      | .ok (e, _) => pure e
      | .error _ => pure ty
    else
      pure ty
  let useOmega := hasArithSignal expandedTy
  let mut expPropPositions : Array (Nat × String) := #[]
  for i in [:binders.size] do
    let b := binders[i]!
    if b.isProp && b.isExplicit && !b.usedInType then
      expPropPositions := expPropPositions.push (i, b.name)
  let vac ← runOne 1000 (checkSemanticVacuous expandedTy useOmega)
  if vac then
    -- Extract a kernel-verified minimal contradictory core (MUS)
    let mut dropped : Std.HashSet Nat := {}
    let mut vacCore : Array String := #[]
    if expPropPositions.size <= 8 then
      for (pos, bname) in expPropPositions do
        let cand := dropped.insert pos
        if ← runOne 800 (checkSubsetProves expandedTy useOmega cand true) then
          dropped := cand
        else
          vacCore := vacCore.push bname
    else
      vacCore := expPropPositions.map (·.2)
    return { vacuousPremises := true, vacuousCore := vacCore }
  let taut ← runOne 1000 (checkSemanticTautology expandedTy useOmega)
  if taut then
    return { tautologyGoal := true }
  -- Step 1: leave-one-out check on live explicit Prop hypotheses (2..6 premises)
  let mut liveExpProps : Array (Nat × String) := #[]
  for (pos, bname) in expPropPositions do
    if !alreadyUnused.contains bname then
      liveExpProps := liveExpProps.push (pos, bname)
  let mut redPairs : Array (Nat × String) := #[]
  if expPropPositions.size >= 2 && expPropPositions.size <= 6 then
    for (pos, bname) in liveExpProps do
      let oneDrop := ({} : Std.HashSet Nat).insert pos
      if ← runOne 600 (checkSubsetProves expandedTy useOmega oneDrop false) then
        redPairs := redPairs.push (pos, bname)
  if redPairs.isEmpty then
    return {}
  -- Step 2: VC111 joint subset reduction — find maximal jointly droppable subset & minimal core
  let mut droppedSet : Std.HashSet Nat := {}
  let mut jointDrop : Array String := #[]
  if redPairs.size == 1 then
    let (p0, n0) := redPairs[0]!
    droppedSet := droppedSet.insert p0
    jointDrop := #[n0]
  else
    for (pos, bname) in redPairs do
      let cand := droppedSet.insert pos
      if ← runOne 600 (checkSubsetProves expandedTy useOmega cand false) then
        droppedSet := cand
        jointDrop := jointDrop.push bname
  let mut minCore : Array String := #[]
  for (pos, bname) in liveExpProps do
    if !droppedSet.contains pos then
      minCore := minCore.push bname
  let overlap := jointDrop.size < redPairs.size
  return {
    redundantPropBinders := redPairs.map (·.2)
    jointlyDroppablePropBinders := jointDrop
    minimalPremiseCore := minCore
    vc111Overlap := overlap
  }

unsafe def main (args : List String) : IO Unit := do
  let runSemantic := !(args.contains "--no-semantic")
  let modArgs := args.filter fun a => a != "--no-semantic"
  if modArgs.isEmpty then
    IO.eprintln "Usage: lake env lean --run export_kernel.lean [--no-semantic] <Module1> [Module2 ...]"
    IO.Process.exit 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modArgs.toArray.map fun m => { module := m.toName, importAll := true : Import }
  let env ← importModules imports {} (loadExts := true)
  let targetPrefixes := modArgs.map fun m => m.toName

  let matchesTarget (modName : Name) : Bool :=
    targetPrefixes.any fun p => p == modName || p.isPrefixOf modName

  let mut modMap : Std.HashMap Nat Name := {}
  for idx in [:env.header.moduleNames.size] do
    modMap := modMap.insert idx env.header.moduleNames[idx]!

  -- Precompute target non-rec defs (for struct forwarding), small Prop predicate defs
  -- (for fast semantic delta-unfolding without blowing up large DSLs), and target theorems.
  let (targetNonRecDefs, targetSmallPropDefs, targetThms)
      : Std.HashSet Name × Std.HashSet Name × Std.HashSet Name := Id.run do
    let rec returnsProp : Expr → Bool
      | .forallE _ _ b _ => returnsProp b
      | .mdata _ b => returnsProp b
      | .sort .zero => true
      | _ => false
    let mut defsSet : Std.HashSet Name := {}
    let mut smallPropSet : Std.HashSet Name := {}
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
                  if dagN <= 64 then
                    smallPropSet := smallPropSet.insert name
            | .thmInfo _ =>
              thmsSet := thmsSet.insert name
            | _ => pure ()
        | none => pure ()
      | none => pure ()
    return (defsSet, smallPropSet, thmsSet)
  let isTargetSmallPropDef (n : Name) : Bool := targetSmallPropDefs.contains n
  let isTargetThm (n : Name) : Bool := targetThms.contains n
  let isTargetThmOrDef (n : Name) : Bool := targetThms.contains n || targetNonRecDefs.contains n

  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  let state : Core.State := { env := env }

  let action : CoreM Unit := do
    for (name, cinfo) in env.constants.map₁.toList do
      if isAuxName name then continue
      let some modIdx := env.getModuleIdxFor? name | continue
      let some modName := modMap[modIdx.toNat]? | continue
      if !matchesTarget modName then continue
      match cinfo with
      | .thmInfo ti =>
        let (dagN, treeN, hot) := measureExpr ti.value
        let (binders, structAudits) ← (auditBinders name isTargetThm isTargetThmOrDef ti.type ti.value).run'
        let unusedProps := binders.filterMap fun b =>
          if b.isProp && !b.usedInType && !b.usedInProof then some b.name else none
        let deadBindingProps := binders.filterMap fun b =>
          if b.isProp && !b.usedInType && !b.usedInProof && b.usedInProofRaw then some b.name else none
        let semRes ←
          if runSemantic && binders.any (fun b => b.isProp && b.isExplicit) then
            runSemanticCutIO env ti.type isTargetSmallPropDef binders unusedProps
          else
            pure ({} : SemanticCutResult)
        let pConsts := ti.value.getUsedConstants
        let tConsts := ti.type.getUsedConstants
        let usesFalse := pConsts.any fun c =>
          c == ``False.elim || c == ``False.rec || c == ``absurd || c == ``Empty.elim
        let usesDec := pConsts.any fun c =>
          c == ``of_decide_eq_true || c == ``of_decide_eq_false || hasSubstr c.toString "decide"
        let axArr ← try
            Lean.collectAxioms name
          catch _ =>
            pure #[]
        let axStrs := axArr.map (·.toString)
        let usesNative := axStrs.any fun a =>
          a == "Lean.ofReduceBool" || a == "Lean.trustCompiler" ||
          hasSubstr a "._native.native_decide." || hasSubstr a "._native.bv_decide."
        let (unsafeD, implD, extD) := scanTrustLeaks env modMap matchesTarget (tConsts ++ pConsts)
        let isInst ← try (Lean.Meta.isInstance name) catch _ => pure false
        let recObj : TheoremAudit := {
          name := name.toString
          module := modName.toString
          kind := "thm"
          isInstance := isInst
          isSelfIdentityGoal := isSelfIdentityGoal ti.type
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
        IO.println (toJson recObj).compress
      | .defnInfo di =>
        -- Export target-module definitions so Level 1 & Boundary Cut can audit specs and call graph
        let defObj ← (auditDef name modName di env isTargetThmOrDef).run'
        IO.println (toJson defObj).compress
      | .opaqueInfo oi =>
        let hasImpl := (Compiler.getImplementedBy? env name).isSome && !isCompilerCtorIdx env name
        let hasExt := isExtern env name
        let opqObj : DefAudit := {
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
        IO.println (toJson opqObj).compress
      | .axiomInfo ai =>
        let tConsts := ai.type.getUsedConstants
        let recObj : TheoremAudit := {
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
        IO.println (toJson recObj).compress
      | _ => continue

  match ← (action.run ctx state).toIO' with
  | .ok _ => pure ()
  | .error e =>
    IO.eprintln s!"[export_kernel] CoreM error: {← e.toMessageData.toString}"
    IO.Process.exit 2
