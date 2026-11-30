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

/-- Run semantic cut checks in isolated `CoreM` calls via `.toIO'` so per-theorem
    heartbeat limits are cleanly caught and never abort the main audit. -/
def runSemanticCutIO (env : Environment) (ty : Expr) (isTargetPropDef : Name → Bool)
    (binders : Array BinderAudit) (alreadyUnused : Array String)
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
  let mut expPropPositions : Array (Nat × String) := #[]
  for i in [:binders.size] do
    let b := binders[i]!
    if b.isProp && b.isExplicit && !b.usedInType then
      expPropPositions := expPropPositions.push (i, b.name)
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
  for (pos, bname) in expPropPositions do
    if !alreadyUnused.contains bname then
      liveExpProps := liveExpProps.push (pos, bname)
  let mut redPairs : Array (Nat × String) := #[]
  if expPropPositions.size >= 2 && expPropPositions.size <= 6 then
    for (pos, bname) in liveExpProps do
      let oneDrop := ({} : Std.HashSet Nat).insert pos
      if ← runMetaBoolIO env 600 (checkSubsetProves expandedTy useOmega oneDrop false) then
        redPairs := redPairs.push (pos, bname)
  if redPairs.isEmpty then
    return {}
  let mut droppedSet : Std.HashSet Nat := {}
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

/-- VC111 Def-Replacement Test (`∀ f, T[d := f]`):
    Replaces every occurrence of executable definition `defName` in theorem type `ty`
    (after unfolding small target `Prop` spec defs, never unfolding `defName` itself)
    with a fresh universally quantified variable `f : typeof defName` and checks whether
    Lean's kernel proves `∀ f, T[defName := f]` without `defName`'s body.

    If `true`, theorem `T` is parametric/vacuous in `defName` (catches `eval x = eval x`,
    `eval x ≥ 0`, `(eval xs).length ≥ 0`, `x = y → eval x = eval y`, `P (eval x) → P (eval x)`)
    and MUST NOT credit `defName` as a verified bridge. -/
def checkDefParametricIO (env : Environment) (thmTy : Expr) (defName : Name)
    (isTargetPropDef : Name → Bool) : IO Bool := do
  let some ci := env.find? defName | return false
  let expandedTy : Expr ←
    if thmTy.getUsedConstants.any isTargetPropDef then
      let initHb ← IO.getNumHeartbeats
      let ctx : Core.Context := {
        fileName := "<vc111-expand>"
        fileMap := default
        maxHeartbeats := 1500 * 1000
        initHeartbeats := initHb
      }
      let st : Core.State := { env := env }
      let pred (n : Name) : Bool := n != defName && isTargetPropDef n
      match ← ((deltaExpand thmTy pred).run ctx st).toIO' with
      | .ok (e, _) => pure e
      | .error _ => pure thmTy
    else
      pure thmTy
  let lvlInsts := collectConstLevels defName expandedTy
  if lvlInsts.size != 1 then
    return false
  let us := lvlInsts[0]!
  if ci.levelParams.length != us.length then
    return false
  let dType := ci.type.instantiateLevelParams ci.levelParams us
  runMetaBoolIO env 600 do
    runIsolated do
      withLocalDeclD `vc111_f dType fun fvar => do
        let replaced := expandedTy.replace fun sub =>
          match sub with
          | .const c _ => if c == defName then some fvar else none
          | _ => none
        let goalTy ← mkForallFVars #[fvar] replaced
        let _ ← check goalTy
        withLCtx {} {} do
          let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
          let (_, mvar2) ← mvar.mvarId!.intros
          let useOmega := hasArithSignal goalTy
          if ← tryCloseGoal mvar2 useOmega (allowAssumption := true) then
            let prf ← instantiateMVars mvar
            let _ ← check prf
            return true
          return false

end LeanCut.Semantic
