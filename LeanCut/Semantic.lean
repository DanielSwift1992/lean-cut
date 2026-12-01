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
  | .const ``Nat _ => return #[mkNatLit 0, mkNatLit 1, mkNatLit 2]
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

end LeanCut.Semantic
