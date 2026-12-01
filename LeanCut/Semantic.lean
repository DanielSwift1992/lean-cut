import Lean
import LeanCut.Types

open Lean Meta

namespace LeanCut.Semantic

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

/-- Fast syntactic filter: only invoke `omega` when the expanded theorem type mentions
    arithmetic, ordering, or boolean atoms. Prevents burning heartbeats in pure
    separation-logic / algebraic libraries where `omega` cannot apply. -/
def hasArithSignal (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    c == ``Nat || c == ``Int || c == ``Fin || c == ``BitVec ||
    c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt ||
    c == ``HAdd.hAdd || c == ``HSub.hSub || c == ``HMul.hMul ||
    c == ``HDiv.hDiv || c == ``HMod.hMod || c == ``Nat.lt || c == ``Nat.le ||
    c == ``Int.lt || c == ``Int.le || c == ``Bool

/-- Try to close a goal in MetaM using fast, sound, kernel-checked procedures:
    `rfl`, `True.intro`, `contradiction`, `omega` (when `useOmega`), and closed `decide`. -/
def tryCloseGoal (mvarId : MVarId) (useOmega : Bool := true) (allowAssumption : Bool := false) : MetaM Bool := do
  if (← try mvarId.refl; pure true catch _ => pure false) then return true
  if (← try
    let ty ← mvarId.getType
    if ty.consumeMData == .const ``True [] then
      mvarId.assign (.const ``True.intro [])
      pure true
    else pure false
  catch _ => pure false) then return true
  if allowAssumption then
    if (← try mvarId.assumption; pure true catch _ => pure false) then return true
  if (← try withTransparency .reducible mvarId.contradiction; pure true catch _ => pure false) then return true
  if allowAssumption then
    -- Try substituting local `x = y` hypotheses and closing by `rfl` / `assumption` (catches `congrArg`-only specs)
    if (← runIsolated do
      let mut g := mvarId
      let lctx ← g.withContext getLCtx
      let mut eqFVars : Array FVarId := #[]
      for decl in lctx do
        if !decl.isImplementationDetail then
          if decl.type.isEq then
            eqFVars := eqFVars.push decl.fvarId
      if eqFVars.isEmpty then return false
      for fv in eqFVars do
        match ← try some <$> Lean.Meta.subst g fv catch _ => pure none with
        | some g' => g := g'
        | none => pure ()
      if (← try g.refl; pure true catch _ => pure false) then return true
      if (← try g.assumption; pure true catch _ => pure false) then return true
      return false) then
      -- Re-run without rollback so `mvarId` actually gets assigned
      let mut g := mvarId
      let lctx ← g.withContext getLCtx
      for decl in lctx do
        if !decl.isImplementationDetail && decl.type.isEq then
          match ← try some <$> Lean.Meta.subst g decl.fvarId catch _ => pure none with
          | some g' => g := g'
          | none => pure ()
      if (← try g.refl; pure true catch _ => pure false) then return true
      if (← try g.assumption; pure true catch _ => pure false) then return true
  if useOmega then
    let omegaOk ← runIsolated do
      try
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
      catch _ => pure false
    if omegaOk then
      -- Re-run outside rollback so `mvarId` is cleanly assigned only when omega succeeds
      let _ ← try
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
      catch _ => pure false
      return true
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
    | .const n _ => n == ``False || n == ``Empty || n == ``PEmpty || n == ``Not || n == ``Ne
    | _ => false

/-- True when a telescope binder is a logical `Prop` hypothesis: either explicit `(h : P)`
    or a non-typeclass implicit `{h : P}`. Excludes typeclass instances `[C]`. -/
private def isLogicalPropHyp (d : LocalDecl) : MetaM Bool := do
  if !(← try isProp d.type catch _ => pure false) then return false
  if d.binderInfo == .default then return true
  if d.binderInfo == .implicit || d.binderInfo == .strictImplicit then
    return (← try isClass? d.type catch _ => pure none).isNone
  return false

def checkSemanticVacuous (expandedTy : Expr) (useOmega : Bool) : MetaM Bool := do
  runIsolated do
    forallTelescope expandedTy fun fvars body => do
      if isNegGoal body then return false
      let mut hasPropPremise := false
      for fv in fvars do
        let d ← fv.fvarId!.getDecl
        if ← isLogicalPropHyp d then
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
        if ← isLogicalPropHyp d then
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

private def runMetaBoolIO (env : Environment) (hbK : Nat) (m : MetaM Bool) : IO Bool := do
  let initHb ← IO.getNumHeartbeats
  let ctx : Core.Context := {
    fileName := "<semantic>"
    fileMap := default
    maxHeartbeats := hbK * 1000
    initHeartbeats := initHb
  }
  let st : Core.State := { env := env }
  match ← (m.run'.run ctx st).toIO' with
  | .ok (b, _) => pure b
  | .error _ => pure false

/-- Extract telescope indices and display names of all droppable logical `Prop` hypotheses
    directly from `expandedTy` (independent of whether the proof term is eta-contracted). -/
private def extractTypePropPositions (expandedTy : Expr) : MetaM (Array (Nat × String)) := do
  forallTelescope expandedTy fun fvars body => do
    let lctx ← getLCtx
    let mut out : Array (Nat × String) := #[]
    for i in [:fvars.size] do
      let fv := fvars[i]!
      let id := fv.fvarId!
      let d := lctx.get! id
      if ← isLogicalPropHyp d then
        let mut usedInType := body.containsFVar id
        if !usedInType then
          for j in [i + 1 : fvars.size] do
            let dj := lctx.get! fvars[j]!.fvarId!
            if dj.type.containsFVar id then
              usedInType := true
              break
        if !usedInType then
          out := out.push (i, d.userName.toString)
    return out

private def runMetaPositionsIO (env : Environment) (hbK : Nat)
    (m : MetaM (Array (Nat × String))) : IO (Array (Nat × String)) := do
  let initHb ← IO.getNumHeartbeats
  let ctx : Core.Context := {
    fileName := "<semantic>"
    fileMap := default
    maxHeartbeats := hbK * 1000
    initHeartbeats := initHb
  }
  let st : Core.State := { env := env }
  match ← (m.run'.run ctx st).toIO' with
  | .ok (arr, _) => pure arr
  | .error _ => pure #[]

/-- Run semantic cut checks in isolated `CoreM` calls via `.toIO'` so per-theorem
    heartbeat limits are cleanly caught and never abort the main audit. -/
def runSemanticCutIO (env : Environment) (ty : Expr) (isTargetPropDef : Name → Bool)
    (_binders : Array BinderAudit) (alreadyUnused : Array String)
    : IO SemanticCutResult := do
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
  let expPropPositions ← runMetaPositionsIO env 800 (extractTypePropPositions expandedTy)
  let vac ← runMetaBoolIO env 1000 (checkSemanticVacuous expandedTy useOmega)
  if vac then
    let mut dropped : Std.HashSet Nat := {}
    let mut vacCore : Array String := #[]
    if expPropPositions.size <= 8 then
      for (pos, bname) in expPropPositions do
        let cand := dropped.insert pos
        if ← runMetaBoolIO env 800 (checkSubsetProves expandedTy useOmega cand true) then
          dropped := cand
        else
          vacCore := vacCore.push bname
    else
      vacCore := expPropPositions.map (·.2)
    return { vacuousPremises := true, vacuousCore := vacCore }
  let taut ← runMetaBoolIO env 1000 (checkSemanticTautology expandedTy useOmega)
  if taut then
    return { tautologyGoal := true }
  let mut liveExpProps : Array (Nat × String) := #[]
  let mut unusedDropBase : Std.HashSet Nat := {}
  for (pos, bname) in expPropPositions do
    if alreadyUnused.contains bname then
      unusedDropBase := unusedDropBase.insert pos
    else
      liveExpProps := liveExpProps.push (pos, bname)
  let mut redPairs : Array (Nat × String) := #[]
  if liveExpProps.size >= 2 && expPropPositions.size <= 6 then
    for (pos, bname) in liveExpProps do
      let oneDrop := unusedDropBase.insert pos
      if ← runMetaBoolIO env 600 (checkSubsetProves expandedTy useOmega oneDrop false) then
        redPairs := redPairs.push (pos, bname)
  if redPairs.isEmpty then
    return {}
  let mut droppedSet : Std.HashSet Nat := unusedDropBase
  let mut jointDrop : Array String := #[]
  if redPairs.size == 1 then
    let (p0, n0) := redPairs[0]!
    droppedSet := droppedSet.insert p0
    jointDrop := #[n0]
  else
    for (pos, bname) in redPairs do
      let cand := droppedSet.insert pos
      if ← runMetaBoolIO env 600 (checkSubsetProves expandedTy useOmega cand false) then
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

/-- Collect all distinct universe level instantiations of `defName` occurring in `e`. -/
private partial def collectConstLevels (defName : Name) (e : Expr) : Array (List Level) :=
  let rec go (e : Expr) (acc : Array (List Level)) : Array (List Level) :=
    match e with
    | .const n us =>
      if n == defName && !acc.contains us then acc.push us else acc
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => acc
  go e #[]

/-- Recursively assert `And` conjuncts of `(val : ty)` into `mvarId`'s local context (bounded depth). -/
private def addAndConjuncts (mvarId : MVarId) (val : Expr) (ty : Expr) : Nat → MetaM MVarId
  | 0 => do
    let g1 ← mvarId.assert `vc111_h ty.consumeMData val
    let (_, g2) ← g1.intro1
    return g2
  | d + 1 => do
    let ty' := ty.consumeMData
    match ty'.and? with
    | some (lhs, rhs) =>
      let leftVal := mkApp3 (.const ``And.left []) lhs rhs val
      let rightVal := mkApp3 (.const ``And.right []) lhs rhs val
      let g1 ← addAndConjuncts mvarId leftVal lhs d
      addAndConjuncts g1 rightVal rhs d
    | none =>
      let g1 ← mvarId.assert `vc111_h ty' val
      let (_, g2) ← g1.intro1
      return g2

/-- Close a goal with `tryCloseGoal`, decomposing top-level `And` conjunctions up to `depth`. -/
private def tryCloseGoalWithAnd (mvarId : MVarId) (useOmega : Bool) : Nat → MetaM Bool
  | 0 => tryCloseGoal mvarId useOmega (allowAssumption := true)
  | d + 1 => do
    if ← tryCloseGoal mvarId useOmega (allowAssumption := true) then
      return true
    mvarId.withContext do
      let ty ← instantiateMVars (← mvarId.getType)
      match ty.consumeMData.and? with
      | some (lhs, rhs) =>
        let ok ← runIsolated do
          let mL ← mkFreshExprSyntheticOpaqueMVar lhs
          let mR ← mkFreshExprSyntheticOpaqueMVar rhs
          if !(← tryCloseGoalWithAnd mL.mvarId! useOmega d) then return false
          if !(← tryCloseGoalWithAnd mR.mvarId! useOmega d) then return false
          let prf := mkApp4 (.const ``And.intro []) lhs rhs (← instantiateMVars mL) (← instantiateMVars mR)
          mvarId.assign prf
          return true
        if ok then
          let mL ← mkFreshExprSyntheticOpaqueMVar lhs
          let mR ← mkFreshExprSyntheticOpaqueMVar rhs
          let _ ← tryCloseGoalWithAnd mL.mvarId! useOmega d
          let _ ← tryCloseGoalWithAnd mR.mvarId! useOmega d
          let prf := mkApp4 (.const ``And.intro []) lhs rhs (← instantiateMVars mL) (← instantiateMVars mR)
          mvarId.assign prf
          return true
        else
          return false
      | none => return false

/-- Shared kernel verifier for conditional VC111 replacement (`T → ∀ f, T[d := f]`)
    and SW4 refusal bypass (`T → T[real := bad]`). Specializes `hT : T` at the goal's
    introduced binders when well-typed and flattens `And` conjuncts before closing. -/
private def proveConditionalReplacement (expandedTy : Expr) (replacedTy : Expr)
    (extraQuantFVar? : Option Expr) : MetaM Bool := do
  runIsolated do
    let bodyWithQuant ← match extraQuantFVar? with
      | some fvar => mkForallFVars #[fvar] replacedTy
      | none => pure replacedTy
    let goalTy ← withLocalDeclD `vc111_hT expandedTy fun hT =>
      mkForallFVars #[hT] bodyWithQuant
    let _ ← check goalTy
    withLCtx {} {} do
      let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
      let (hTId, g1) ← mvar.mvarId!.intro1
      let g2 ← match extraQuantFVar? with
        | some _ => do
          let (_, gNext) ← g1.intro1
          pure gNext
        | none => pure g1
      let (xs, g3) ← g2.intros
      let g4 ← g3.withContext do
        let hTExpr := mkFVar hTId
        let instExpr := mkAppN hTExpr (xs.map mkFVar)
        match ← try some <$> inferType instExpr catch _ => pure none with
        | some instTy =>
          try
            let _ ← check instExpr
            addAndConjuncts g3 instExpr instTy 4
          catch _ => pure g3
        | none => pure g3
      let useOmega := hasArithSignal goalTy
      if ← tryCloseGoalWithAnd g4 useOmega 4 then
        let prf ← instantiateMVars mvar
        let _ ← check prf
        return true
      return false

private def expandPropDefsIO (env : Environment) (thmTy : Expr) (exclude : Name)
    (isTargetPropDef : Name → Bool) : IO Expr := do
  if thmTy.getUsedConstants.any isTargetPropDef then
    let initHb ← IO.getNumHeartbeats
    let ctx : Core.Context := {
      fileName := "<vc111-expand>"
      fileMap := default
      maxHeartbeats := 1500 * 1000
      initHeartbeats := initHb
    }
    let st : Core.State := { env := env }
    let pred (n : Name) : Bool := n != exclude && isTargetPropDef n
    match ← ((deltaExpand thmTy pred).run ctx st).toIO' with
    | .ok (e, _) => pure e
    | .error _ => pure thmTy
  else
    pure thmTy

/-- VC111 Conditional Def-Replacement Test (`T → ∀ f, T[d := f]`):
    Replaces every occurrence of executable definition `defName` in theorem type `ty`
    (after unfolding small target `Prop` spec defs, never unfolding `defName` itself)
    with a fresh universally quantified variable `f : typeof defName` and checks whether
    Lean's kernel proves `T → ∀ f, T[defName := f]` without `defName`'s body.

    Catches standalone parametric claims (`eval x = eval x`, `eval x ≥ 0`,
    `(eval xs).length ≥ 0`, `x = y → eval x = eval y`, `P (eval x) → P (eval x)`)
    AND conjunctive piggybacking (`eval x = eval x ∧ verifiedStep x > 0`). -/
def checkDefParametricIO (env : Environment) (thmTy : Expr) (defName : Name)
    (isTargetPropDef : Name → Bool) : IO Bool := do
  let some ci := env.find? defName | return false
  let expandedTy ← expandPropDefsIO env thmTy defName isTargetPropDef
  let lvlInsts := collectConstLevels defName expandedTy
  if lvlInsts.size != 1 then
    return false
  let us := lvlInsts[0]!
  if ci.levelParams.length != us.length then
    return false
  let dType := ci.type.instantiateLevelParams ci.levelParams us
  runMetaBoolIO env 700 do
    runIsolated do
      withLocalDeclD `vc111_f dType fun fvar => do
        let replaced := expandedTy.replace fun sub =>
          match sub with
          | .const c _ => if c == defName then some fvar else none
          | _ => none
        proveConditionalReplacement expandedTy replaced (some fvar)

/-- Three-valued + type-checked SW0/SW4 outcome for a refusal counterexample `realDef := badDef`:
    - `refuted`: Meta.check verified a proof of `¬ T[realDef := badDef]` (true refusal witness)
    - `bypassed`: Meta.check verified `T → T[realDef := badDef]` (spec accepts the bad stub)
    - `invalidType`: `badDef` does not have the same type (or universe arity) as `realDef`
    - `inconclusive`: bounded probe proved neither (by SW0, NOT a refusal witness) -/
inductive RefusalOutcome where
  | refuted
  | bypassed
  | invalidType
  | inconclusive
  deriving BEq, Inhabited

/-- Generate a small set of concrete closed sample terms of type `ty` for SW4 refutation witnesses. -/
private def sampleTermsForType (ty : Expr) (bi : BinderInfo := .default) : MetaM (Array Expr) := do
  -- For typeclass binders `[C α]`, try typeclass synthesis first
  if bi == .instImplicit then
    try
      let inst ← synthInstance ty
      return #[inst]
    catch _ => return #[]
  let ty' ← whnfR ty
  match ty'.getAppFn.consumeMData with
  | .const ``Nat _ => return #[mkNatLit 0, mkNatLit 1, mkNatLit 2, mkNatLit 101]
  | .const ``Bool _ => return #[.const ``Bool.false [], .const ``Bool.true []]
  | .const ``Int _ => return #[mkApp (.const ``Int.ofNat []) (mkNatLit 0), mkApp (.const ``Int.ofNat []) (mkNatLit 1)]
  | .const ``String _ => return #[mkStrLit ""]
  | .const ``List [u] =>
    let args := ty'.getAppArgs
    if args.size == 1 then return #[mkApp (.const ``List.nil [u]) args[0]!]
    else return #[]
  | .const ``Option [u] =>
    let args := ty'.getAppArgs
    if args.size == 1 then return #[mkApp (.const ``Option.none [u]) args[0]!]
    else return #[]
  | _ =>
    -- Fall back to `synthInstance` if class, otherwise `Inhabited.default`
    try
      let env ← getEnv
      match ty'.getAppFn.consumeMData with
      | .const cn _ =>
        if isClass env cn then
          let inst ← synthInstance ty'
          return #[inst]
      | _ => pure ()
    catch _ => pure ()
    try
      let u ← getLevel ty'
      match u with
      | .succ u' =>
        let instTy := mkApp (.const ``Inhabited [u']) ty'
        let inst ← synthInstance instTy
        return #[mkApp2 (.const ``Inhabited.default [u']) ty' inst]
      | _ => return #[]
    catch _ => return #[]

/-- Try to construct a Meta.check-verified proof of `¬ targetTy` (i.e. `targetTy → False`)
    by instantiating leading quantifiers with small concrete witnesses (up to 16 combinations)
    and proving `False` via `contradiction`, `omega`, or closed `decide`. -/
private def tryProveNegation (targetTy : Expr) : MetaM Bool := do
  runIsolated do
    let negTy := mkForall `h .default targetTy (.const ``False [])
    let _ ← check negTy
    -- Enumerate up to 16 concrete argument tuples for leading ∀ binders
    let rec collectTuples (e : Expr) (acc : Array (Array Expr)) : Nat → MetaM (Array (Array Expr))
      | 0 => return acc
      | f + 1 => do
        if acc.isEmpty then return acc
        match e.consumeMData with
        | .forallE _ d b bi =>
          let mut next : Array (Array Expr) := #[]
          for pref in acc do
            if next.size >= 16 then break
            let dInst := d.instantiateRev pref
            let isP ← try isProp dInst catch _ => pure false
            if isP then
              let prfOpt ← runIsolated (do
                let m ← mkFreshExprSyntheticOpaqueMVar dInst
                if ← tryCloseGoal m.mvarId! (hasArithSignal dInst) then
                  return true
                return false)
              if prfOpt then
                let m ← mkFreshExprSyntheticOpaqueMVar dInst
                let _ ← tryCloseGoal m.mvarId! (hasArithSignal dInst)
                let p ← instantiateMVars m
                next := next.push (pref.push p)
            else
              let samples ← sampleTermsForType dInst bi
              for s in samples do
                if next.size >= 16 then break
                next := next.push (pref.push s)
          collectTuples b next f
        | _ => return acc
    let tuples ← collectTuples targetTy #[#[]] 6
    let useOmega := hasArithSignal targetTy
    for args in tuples do
      let ok ← runIsolated do
        withLCtx {} {} do
          let mvar ← mkFreshExprSyntheticOpaqueMVar negTy
          let (hId, g1) ← mvar.mvarId!.intro1
          let g2 ← g1.withContext do
            let appExpr := mkAppN (mkFVar hId) args
            let appTy ← inferType appExpr
            let _ ← check appExpr
            let gA ← g1.assert `sw4_inst appTy appExpr
            let (_, gB) ← gA.intro1
            pure gB
          -- Try standard `False` closers (`contradiction`, `omega`)
          if ← tryCloseGoal g2 useOmega (allowAssumption := true) then
            let prf ← instantiateMVars mvar
            let _ ← check prf
            return true
          -- Also try closed `decide` on `¬ appTy`
          let decOk ← g2.withContext do
            let appExpr := mkAppN (mkFVar hId) args
            let appTy ← inferType appExpr
            if !appTy.hasFVar then
              try
                let notApp := mkApp (.const ``Not []) appTy
                let notPrf ← mkDecideProof notApp
                g2.assign (mkApp notPrf appExpr)
                return true
              catch _ => return false
            else return false
          if decOk then
            let prf ← instantiateMVars mvar
            let _ ← check prf
            return true
          return false
      if ok then return true
    return false

/-- SW4 Refusal Check (`realDef := badDef`):
    Replaces `realDef` with `badDef` (unfolding `badDef` when non-recursive) in `thmTy` and
    checks both directions in Lean's kernel:
      1. `refuted`: kernel verified `¬ T[realDef := badDef]` (true SW0/SW4 refusal witness)
      2. `bypassed`: kernel verified `T → T[realDef := badDef]` (spec accepts the bad stub)
      3. `inconclusive`: neither direction closed within budget (not counted as a refusal) -/
def checkDefRefusalIO (env : Environment) (thmTy : Expr) (realDef badDef : Name)
    (isTargetPropDef : Name → Bool) : IO RefusalOutcome := do
  let some realCi := env.find? realDef | return .invalidType
  let some badCi := env.find? badDef | return .invalidType
  let expandedTy ← expandPropDefsIO env thmTy realDef isTargetPropDef
  let lvlInsts := collectConstLevels realDef expandedTy
  if lvlInsts.size != 1 then
    return .inconclusive
  let us := lvlInsts[0]!
  if realCi.levelParams.length != us.length || badCi.levelParams.length != us.length then
    return .invalidType
  -- Verify `realDef` and `badDef` have definitionally equal types before running probes!
  let realTy := realCi.type.instantiateLevelParams realCi.levelParams us
  let badTy := badCi.type.instantiateLevelParams badCi.levelParams us
  let typesCompat ← runMetaBoolIO env 400 (isDefEq realTy badTy)
  if !typesCompat then
    return .invalidType
  let replacedRaw := expandedTy.replace fun sub =>
    match sub with
    | .const c _ => if c == realDef then some (.const badDef us) else none
    | _ => none
  let canUnfoldBad := match badCi with
    | .defnInfo di => !di.value.getUsedConstants.contains badDef
    | _ => false
  let replacedTy : Expr ←
    if canUnfoldBad then
      let initHb ← IO.getNumHeartbeats
      let ctx : Core.Context := {
        fileName := "<sw4-expand-bad>"
        fileMap := default
        maxHeartbeats := 1500 * 1000
        initHeartbeats := initHb
      }
      let st : Core.State := { env := env }
      match ← ((deltaExpand replacedRaw (fun n => n == badDef)).run ctx st).toIO' with
      | .ok (e, _) => pure e
      | .error _ => pure replacedRaw
    else
      pure replacedRaw
  if ← runMetaBoolIO env 700 (tryProveNegation replacedTy) then
    return .refuted
  if ← runMetaBoolIO env 700 (proveConditionalReplacement expandedTy replacedTy none) then
    return .bypassed
  return .inconclusive

/-- Automatically synthesize type-safe degenerate poison mutants for a monomorphic executable
    definition `defName` (e.g. `fun _ => 0`, `fun _ => 1`, `fun _ => false`, `fun _ => true`,
    `fun _ => ""`, `fun _ => none`, `fun _ => []`, `fun _ => #[]`, and identity projections),
    strictly skipping any candidate already definitionally equal (`isDefEq`) to `defName`'s body. -/
def synthAutoMutantsIO (env : Environment) (defName : Name) : IO (Array (String × Expr)) := do
  let some (.defnInfo di) := env.find? defName | return #[]
  if !di.levelParams.isEmpty then return #[]
  let initHb ← IO.getNumHeartbeats
  let ctx : Core.Context := {
    fileName := "<auto-sw4-synth>"
    fileMap := default
    maxHeartbeats := 250 * 1000
    initHeartbeats := initHb
  }
  let st : Core.State := { env := env }
  let action : MetaM (Array (String × Expr)) := do
    forallTelescope di.type fun fvars ret => do
      let retW ← whnf ret
      let mut cands : Array (String × Expr) := #[]
      if retW.isConstOf ``Nat then
        cands := cands.push ("fun _ => 0", mkNatLit 0)
        cands := cands.push ("fun _ => 1", mkNatLit 1)
      else if retW.isConstOf ``Int then
        cands := cands.push ("fun _ => 0", mkApp (.const ``Int.ofNat []) (mkNatLit 0))
        cands := cands.push ("fun _ => 1", mkApp (.const ``Int.ofNat []) (mkNatLit 1))
      else if retW.isConstOf ``Bool then
        cands := cands.push ("fun _ => false", .const ``Bool.false [])
        cands := cands.push ("fun _ => true", .const ``Bool.true [])
      else if retW.isConstOf ``String then
        cands := cands.push ("fun _ => \"\"", mkStrLit "")
      else if retW.isAppOfArity ``Option 1 then
        let α := retW.appArg!
        if let some u ← try
            let lvl ← getLevel α
            match lvl with
            | .succ u' => if !u'.hasParam then pure (some u') else pure none
            | _ => pure none
          catch _ => pure none then
          cands := cands.push ("fun _ => none", mkApp (.const ``Option.none [u]) α)
      else if retW.isAppOfArity ``List 1 then
        let α := retW.appArg!
        if let some u ← try
            let lvl ← getLevel α
            match lvl with
            | .succ u' => if !u'.hasParam then pure (some u') else pure none
            | _ => pure none
          catch _ => pure none then
          cands := cands.push ("fun _ => []", mkApp (.const ``List.nil [u]) α)
      else if retW.isAppOfArity ``Array 1 then
        let α := retW.appArg!
        if let some u ← try
            let lvl ← getLevel α
            match lvl with
            | .succ u' => if !u'.hasParam then pure (some u') else pure none
            | _ => pure none
          catch _ => pure none then
          cands := cands.push ("fun _ => #[]", mkApp (.const ``Array.empty [u]) α)
      -- Alpha-invariant identity projection mutant by 1-based explicit parameter position
      let mut addedId := false
      let mut expPos : Nat := 0
      for fv in fvars do
        let d ← fv.fvarId!.getDecl
        if d.binderInfo == .default then
          expPos := expPos + 1
          if !addedId && (← try isDefEq d.type ret catch _ => pure false) then
            cands := cands.push (s!"arg#{expPos} (id)", fv)
            addedId := true
      let mut out : Array (String × Expr) := #[]
      for (lbl, body) in cands do
        let okOpt : Option Expr ← try
          let lam ← mkLambdaFVars fvars body
          let lam ← instantiateMVars lam
          if lam.hasExprMVar || lam.hasLevelMVar || lam.hasFVar then
            pure none
          else
            let _ ← check lam
            let lamTy ← inferType lam
            if !(← isDefEq lamTy di.type) then
              pure none
            else if ← isDefEq di.value lam then
              -- Skip degenerate mutants that are already definitionally equal to the real function!
              pure none
            else
              pure (some lam)
        catch _ => pure none
        if let some lam := okOpt then
          out := out.push (lbl, lam)
      return out
  match ← (action.run'.run ctx st).toIO' with
  | .ok (arr, _) => pure arr
  | .error _ => pure #[]

/-- Auto-SW4 Refusal Check (`realDef := mutExpr`) for an automatically synthesized mutant term.
    Follows the exact SW0/SW4 contract as `checkDefRefusalIO`:
      1. `refuted`: `Meta.check` verified `¬ T[realDef := mutExpr]`
      2. `bypassed`: `Meta.check` verified `T → T[realDef := mutExpr]`
      3. `inconclusive`: neither direction closed within budget -/
def checkExprRefusalIO (env : Environment) (thmTy : Expr) (realDef : Name) (mutExpr : Expr)
    (isTargetPropDef : Name → Bool) : IO RefusalOutcome := do
  let some (.defnInfo di) := env.find? realDef | return .invalidType
  if !di.levelParams.isEmpty then return .inconclusive
  -- Verify `mutExpr` is closed, well-typed, and definitionally compatible with `di.type` BEFORE substitution/betaReduce!
  let mutTypeOk ← runMetaBoolIO env 300 do
    if mutExpr.hasExprMVar || mutExpr.hasLevelMVar || mutExpr.hasFVar then
      return false
    let _ ← check mutExpr
    let mTy ← inferType mutExpr
    isDefEq mTy di.type
  if !mutTypeOk then
    return .invalidType
  let expandedTy ← expandPropDefsIO env thmTy realDef isTargetPropDef
  let lvlInsts := collectConstLevels realDef expandedTy
  if lvlInsts.size != 1 || !lvlInsts[0]!.isEmpty then
    return .inconclusive
  let replacedRaw := expandedTy.replace fun sub =>
    match sub with
    | .const c _ => if c == realDef then some mutExpr else none
    | _ => none
  let replacedTy ← do
    let initHb ← IO.getNumHeartbeats
    let ctx : Core.Context := {
      fileName := "<auto-sw4-beta>"
      fileMap := default
      maxHeartbeats := 300 * 1000
      initHeartbeats := initHb
    }
    let st : Core.State := { env := env }
    match ← ((Core.betaReduce replacedRaw).run ctx st).toIO' with
    | .ok (e, _) => pure e
    | .error _ => pure replacedRaw
  let typeOk ← runMetaBoolIO env 300 (do let _ ← check replacedTy; return true)
  if !typeOk then
    return .invalidType
  if ← runMetaBoolIO env 500 (tryProveNegation replacedTy) then
    return .refuted
  if ← runMetaBoolIO env 500 (proveConditionalReplacement expandedTy replacedTy none) then
    return .bypassed
  return .inconclusive

structure ShortcutCheckResult where
  tactic : String
  shortcutDag : Nat
  droppedAxioms : Array String := #[]
  deriving Inhabited

/-- Count distinct `Expr` subterms (DAG nodes), matching `Kernel.measureExpr`. -/
def measureExprDag (e : Expr) : Nat :=
  let rec go (e : Expr) (seen : Std.HashSet Expr) : Std.HashSet Expr :=
    if seen.contains e then seen
    else
      let seen1 := seen.insert e
      match e with
      | .app f a => go a (go f seen1)
      | .lam _ t b _ => go b (go t seen1)
      | .forallE _ t b _ => go b (go t seen1)
      | .letE _ t v b _ => go b (go v (go t seen1))
      | .mdata _ b => go b seen1
      | .proj _ _ b => go b seen1
      | _ => seen1
  (go e {}).size

/-- True when `target` is reachable from `roots` through constant references in `env`
    (checking both types and values of definitions, theorems, and opaques).
    Blocks both direct AND indirect circularity (e.g. a `Decidable` instance whose proof
    calls `target`, which `decide` could otherwise reuse to "re-prove" `target`). -/
private def usesConstTransitively (env : Environment) (target : Name) (roots : Array Name) : Bool := Id.run do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let cur := stack.back!
    stack := stack.pop
    if cur == target then
      return true
    if visited.contains cur then
      continue
    visited := visited.insert cur
    if let some ci := env.find? cur then
      for c in ci.type.getUsedConstants do
        if !visited.contains c then
          stack := stack.push c
      let valOpt : Option Expr := match ci with
        | .defnInfo di => some di.value
        | .thmInfo ti => some ti.value
        | .opaqueInfo oi => some oi.value
        | _ => none
      if let some val := valOpt then
        for c in val.getUsedConstants do
          if !visited.contains c then
            stack := stack.push c
  return false

/-- True when `d` is a tiny finite domain safe for bounded kernel `decide` enumeration. -/
private def isTinyDecideDomain (d : Expr) : Bool :=
  match d.consumeMData with
  | .const n _ => n == ``Bool || n == ``Unit || n == ``PUnit || n == ``Empty || n == ``PEmpty
  | .app (.const n _) arg =>
    if n == ``Fin then
      match arg.consumeMData with
      | .lit (.natVal k) => k <= 16
      | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal k))) _ => k <= 16
      | _ => false
    else false
  | _ => false

/-- Guard `mkDecideProof` across the entire expression tree (including nested `And`/`Or`/`Not`,
    `Exists`, and non-recursive `def` wrappers up to depth 4): requires zero free variables,
    no `UInt*`/`Char`/`BitVec`, and at most 2 total quantifiers (`∀` or `∃`), each strictly
    over a tiny finite domain (`Bool`, `Unit`, `PUnit`, `Empty`, `PEmpty`, or `Fin n` with `n <= 16`).
    Fails closed (`false`) if a `Prop`-returning `def` exceeds the unfolding depth or is recursive. -/
private def isBigFiniteConst (c : Name) : Bool :=
  c == ``UInt8 || c == ``UInt16 || c == ``UInt32 || c == ``UInt64 ||
  c == ``USize || c == ``Char || c == ``BitVec

private partial def canRunSafeDecide (env : Environment) (e : Expr) : Bool :=
  if e.hasFVar then false
  else
    let rec go (e : Expr) (qRem : Nat) (unfoldDepth : Nat) (vis : Std.HashSet Name)
        : Option Nat :=
      let e := e.consumeMData
      -- Reject `@Exists α p` unless `α` is a tiny finite domain and quantifier budget permits
      if e.isAppOfArity ``Exists 2 then
        let α := e.appFn!.appArg!
        let p := e.appArg!
        if qRem == 0 || !isTinyDecideDomain α then none
        else
          match p.consumeMData with
          | .lam _ _ body _ => go body (qRem - 1) unfoldDepth vis
          | _ => go p (qRem - 1) unfoldDepth vis
      else
        match e with
        | .fvar _ => none
        | .forallE _ d b _ =>
          if qRem == 0 || !isTinyDecideDomain d then none
          else go b (qRem - 1) unfoldDepth vis
        | .lam _ d b _ =>
          match go d qRem unfoldDepth vis with
          | some q1 => go b q1 unfoldDepth vis
          | none => none
        | .letE _ t v b _ =>
          match go t qRem unfoldDepth vis with
          | some q1 =>
            match go v q1 unfoldDepth vis with
            | some q2 => go b q2 unfoldDepth vis
            | none => none
          | none => none
        | .proj _ _ b => go b qRem unfoldDepth vis
        | .app f a =>
          -- Reject `Fin n` anywhere if `n` is not a tiny literal <= 16
          if f.consumeMData.isConstOf ``Fin && !isTinyDecideDomain e then none
          else
            match go f qRem unfoldDepth vis with
            | some q1 => go a q1 unfoldDepth vis
            | none => none
        | .const c _ =>
          if isBigFiniteConst c then none
          else
            match env.find? c with
            | some (.defnInfo di) =>
              -- Unfold user/target `Prop`-returning defs (excluding core logical connectives)
              let isCoreConn :=
                c == ``Not || c == ``Iff || c == ``Ne || c == ``LE.le || c == ``LT.lt ||
                c == ``GE.ge || c == ``GT.gt || c == ``Nat.lt || c == ``Nat.le ||
                c == ``Int.lt || c == ``Int.le || c == ``BEq.beq || c == ``Decidable.decide
              let returnsP : Bool :=
                let rec rp : Expr → Bool
                  | .forallE _ _ b _ => rp b
                  | .mdata _ b => rp b
                  | .sort .zero => true
                  | _ => false
                rp di.type
              if returnsP && !isCoreConn then
                if unfoldDepth == 0 || vis.contains c then none
                else go di.value qRem (unfoldDepth - 1) (vis.insert c)
              else some qRem
            | _ => some qRem
        | _ => some qRem
    (go e 2 4 {}).isSome

/-- Verify a candidate shortcut proof against the actual Lean 4 kernel (`Lean.addDecl` in an
    isolated state) and accept it only when:
      1. `prf` is closed (zero Expr/Level mvars, zero fvars) and does not transitively depend on `thmName`;
      2. Lean's kernel accepts `prf : origTy` under `levelParams`;
      3. `prf` introduces ZERO axioms outside `origAxSet`;
      4. `prf` either strictly drops >= 1 axiom OR compresses DAG nodes by >= 4x (with `origDag >= 40`). -/
private def verifyShortcutCandidate (thmName : Name) (levelParams : List Name) (origTy : Expr)
    (origDag : Nat) (origAxSet : Std.HashSet String) (tacticName : String) (prf : Expr)
    : MetaM (Option ShortcutCheckResult) := do
  let prf ← instantiateMVars prf
  if prf.hasExprMVar || prf.hasLevelMVar || prf.hasFVar then
    return none
  let env ← getEnv
  if usesConstTransitively env thmName prf.getUsedConstants then
    return none
  let saved ← saveState
  let axOpt : Option (Array Name) ← try
    let tmpName := Name.str (.str .anonymous "_lean_cut_shortcut") tacticName
    Lean.addDecl (.thmDecl {
      name := tmpName
      levelParams := levelParams
      type := origTy
      value := prf
    })
    let axArr ← Lean.collectAxioms tmpName
    restoreState saved
    pure (some axArr)
  catch _ =>
    restoreState saved
    pure none
  let some axArr := axOpt | return none
  let mut newAxSet : Std.HashSet String := {}
  for a in axArr do
    let s := a.toString
    if !origAxSet.contains s then
      return none
    newAxSet := newAxSet.insert s
  let dropped := (origAxSet.toList.toArray.filter fun a => !newAxSet.contains a).qsort (· < ·)
  let sDag := measureExprDag prf
  if !dropped.isEmpty || (origDag >= 40 && sDag * 4 <= origDag) then
    return some { tactic := tacticName, shortcutDag := sDag, droppedAxioms := dropped }
  return none

private def tryShortcutTactic (thmName : Name) (levelParams : List Name) (origTy : Expr)
    (origDag : Nat) (origAxSet : Std.HashSet String) (tacticName : String)
    (solve : MVarId → MetaM Bool) : MetaM (Option ShortcutCheckResult) := do
  let saved ← saveState
  let prfOpt : Option Expr ← try
    withLCtx {} {} do
      let mvar ← mkFreshExprSyntheticOpaqueMVar origTy
      if ← solve mvar.mvarId! then
        let prf ← instantiateMVars mvar
        pure (some prf)
      else
        pure none
  catch _ => pure none
  restoreState saved
  match prfOpt with
  | some prf => verifyShortcutCandidate thmName levelParams origTy origDag origAxSet tacticName prf
  | none => return none

/-- Probe whether the exact theorem type `origTy` has a kernel-verified direct shortcut proof
    (`rfl`, `assumption`, `decide`, or `omega`) that strictly drops axioms or compresses DAG >= 4x. -/
def checkShortcutProof (thmName : Name) (levelParams : List Name) (origTy : Expr)
    (origDag : Nat) (origAxSet : Std.HashSet String) : MetaM (Option ShortcutCheckResult) := do
  -- 1. `rfl`
  if let some res ← tryShortcutTactic thmName levelParams origTy origDag origAxSet "rfl" (fun m => do
    let (_, g) ← m.intros
    g.refl
    return true) then
    return some res
  -- 2. `assumption`
  if let some res ← tryShortcutTactic thmName levelParams origTy origDag origAxSet "assumption" (fun m => do
    let (_, g) ← m.intros
    g.assumption
    return true) then
    return some res
  -- 3. `decide` (closed propositions over tiny finite domains only)
  if canRunSafeDecide (← getEnv) origTy then
    if let some res ← tryShortcutTactic thmName levelParams origTy origDag origAxSet "decide" (fun m => do
      let prf ← mkDecideProof origTy
      m.assign prf
      return true) then
      return some res
  -- 4. `omega` (only when arithmetic signal is present and proof is bloated or uses classical/quot axioms)
  let worthOmega := origDag >= 40 || origAxSet.contains "Classical.choice" ||
    origAxSet.contains "Quot.sound" || origAxSet.contains "propext"
  if worthOmega && hasArithSignal origTy then
    if let some res ← tryShortcutTactic thmName levelParams origTy origDag origAxSet "omega" (fun m => do
      let (_, g) ← m.intros
      g.withContext do
        let ty ← instantiateMVars (← g.getType)
        let runOmegaOn (gFalse : MVarId) : MetaM Bool := do
          gFalse.withContext do
            let lctx ← getLCtx
            let mut facts : List Expr := []
            for decl in lctx do
              if !decl.isImplementationDetail && (← isProp decl.type) then
                facts := decl.toExpr :: facts
            Elab.Tactic.Omega.omega facts gFalse
            return true
        if ty.consumeMData == .const ``False [] then
          runOmegaOn g
        else if ty.consumeMData.isAppOfArity ``Not 1 then
          let (_, g2) ← g.intro1
          runOmegaOn g2
        else
          let byContraGoal? : Option MVarId ← do
            -- Prefer constructive `Decidable.byContradiction` so `omega` introduces ZERO axioms
            -- on decidable arithmetic goals (allowing it to both compress constructive proofs
            -- and drop `Classical.choice` from classical proofs).
            let constructive? : Option MVarId ← try
              let decInst ← synthInstance (mkApp (.const ``Decidable []) ty)
              let notTy := mkApp (.const ``Not []) ty
              let subTy := mkForall `h .default notTy (.const ``False [])
              let subMVar ← mkFreshExprSyntheticOpaqueMVar subTy
              let prf := mkApp3 (.const ``Decidable.byContradiction []) ty decInst subMVar
              g.assign prf
              pure (some subMVar.mvarId!)
            catch _ => pure none
            match constructive? with
            | some g1 => pure (some g1)
            | none => g.byContra?
          match byContraGoal? with
          | none => return true
          | some g1 =>
            let (_, g2) ← g1.intro1
            runOmegaOn g2) then
      return some res
  return none

/-- Run `checkShortcutProof` in an isolated `CoreM` call with a strict 200k heartbeat cap. -/
def checkShortcutProofIO (env : Environment) (thmName : Name) (levelParams : List Name)
    (origTy : Expr) (origDag : Nat) (origAxioms : Array String)
    : IO (Option ShortcutCheckResult) := do
  let origAxSet := origAxioms.foldl (·.insert ·) {}
  let initHb ← IO.getNumHeartbeats
  let ctx : Core.Context := {
    fileName := "<shortcut>"
    fileMap := default
    maxHeartbeats := 200 * 1000
    initHeartbeats := initHb
  }
  let st : Core.State := { env := env }
  match ← ((checkShortcutProof thmName levelParams origTy origDag origAxSet).run'.run ctx st).toIO' with
  | .ok (res, _) => pure res
  | .error _ => pure none

end LeanCut.Semantic
