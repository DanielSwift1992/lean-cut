import Lean
import LeanCut.Types
import LeanCut.Kernel
import LeanCut.Semantic

open Lean

namespace LeanCut.Seam

private def resolveNames (allNames : Array String) (requested : Array String)
    : Array String × Array String := Id.run do
  let mut resolved : Array String := #[]
  let mut seen : Std.HashSet String := {}
  let mut missing : Array String := #[]
  for req in requested do
    if allNames.contains req then
      if !seen.contains req then
        seen := seen.insert req
        resolved := resolved.push req
    else
      let suffix := "." ++ req
      let matchesArr := allNames.filter fun n => n.endsWith suffix
      if matchesArr.isEmpty then
        missing := missing.push req
      else
        for m in matchesArr do
          if !seen.contains m then
            seen := seen.insert m
            resolved := resolved.push m
  return (resolved, missing)

private def resolveEntries (allDefNames : Array String) (requested : Array String)
    : Array String × Array String :=
  if requested.isEmpty then
    let auto := allDefNames.filter fun n => n == "main" || n.endsWith ".main"
    (auto, #[])
  else
    resolveNames allDefNames requested

private def matchesAllowedList (name : String) (allowed : Array String) : Bool :=
  allowed.any fun a => name == a || name.endsWith ("." ++ a)

/-- Compute the execution-to-proof Seam Cut (SW1–SW3b / BookCourt / VC111 `T[d := f]`):
    - Walks the executable call graph from `entries` (auto-detecting `main` if empty)
    - Skips compiler field-accessor projections (`isProjFn`) from `UNCOVERED-EXEC` while traversing them
    - Runs kernel-verified VC111 def-replacement (`∀ f, T[d := f]`) so vacuous/parametric
      theorems (e.g. `eval x = eval x`, `eval x ≥ 0`, `List.length (eval xs) ≥ 0`) NEVER credit `d`
    - Separates `DECLARED-PREMISE` (`allowed_premises` in `lean-cut.toml`) from `UNCOVERED-EXEC`
    - Verifies every declared theorem in `claims` -/
def analyzeSeam (extracted : Kernel.ExtractedKernel) (audit : AuditResult)
    (entries : Array String) (claims : Array String := #[])
    (allowedPremises : Array String := #[]) (allowedEscapes : Array String := #[])
    (strictBoundary : Bool := false) (runParametricCheck : Bool := true)
    : IO SeamReport := do
  let allDefs := extracted.defs ++ extracted.opaques
  let thms := extracted.theorems

  let mut defsByName : Std.HashMap String DefAudit := {}
  let mut propDefNames : Std.HashSet String := {}
  let mut projFnNames : Std.HashSet String := {}
  let mut execDefNames : Std.HashSet String := {}
  let mut allDefNames : Array String := #[]

  for d in allDefs do
    defsByName := defsByName.insert d.name d
    allDefNames := allDefNames.push d.name
    if d.isPropDef then
      propDefNames := propDefNames.insert d.name
    else if d.isProjFn then
      projFnNames := projFnNames.insert d.name
    else
      execDefNames := execDefNames.insert d.name
  allDefNames := allDefNames.qsort (· < ·)

  let (resolvedEntries, missingEntries) := resolveEntries allDefNames entries

  -- 1. BFS reachable defs from resolved entrypoints, recording shortest witness call path
  let mut shortestPath : Std.HashMap String (Array String) := {}
  let mut queue : Array String := #[]
  let mut qHead : Nat := 0
  for e in resolvedEntries do
    if !shortestPath.contains e then
      shortestPath := shortestPath.insert e #[e]
      queue := queue.push e

  while qHead < queue.size do
    let cur := queue[qHead]!
    qHead := qHead + 1
    if let some d := defsByName[cur]? then
      let curPath := shortestPath.getD cur #[cur]
      for nxt in d.defConsts do
        if defsByName.contains nxt && !shortestPath.contains nxt then
          shortestPath := shortestPath.insert nxt (curPath.push nxt)
          queue := queue.push nxt

  let mut reachable : Array String := #[]
  let mut skippedProj : Nat := 0
  for (n, _) in shortestPath.toList do
    if execDefNames.contains n then
      reachable := reachable.push n
    else if projFnNames.contains n then
      skippedProj := skippedProj + 1
  reachable := reachable.qsort (· < ·)
  let reachableSet : Std.HashSet String := reachable.foldl (·.insert ·) {}

  -- 2. Identify Level-1 clean theorems (no sorry, custom axiom, degen spec, vacuous, tautology, self-id)
  let mut badL1 : Std.HashSet String := {}
  for s in audit.sorryHits do badL1 := badL1.insert s
  for c in audit.customAxiomHits do badL1 := badL1.insert c.theoremName
  for d in audit.degenSpecHits do badL1 := badL1.insert d.theoremName
  for v in audit.semanticVacuousHits do badL1 := badL1.insert v.theoremName
  for t in audit.semanticTautologyHits do badL1 := badL1.insert t
  for r in thms do
    if r.isSelfIdentityGoal then badL1 := badL1.insert r.name

  let cleanThms := thms.filter fun r => !badL1.contains r.name

  -- Expand Prop spec-defs so `theorem ok : ValidSpec x` finds exec defs inside `ValidSpec`
  let mut propDefClosure : Std.HashMap String (Std.HashSet String) := {}
  for pname in propDefNames.toList do
    let mut seenP : Std.HashSet String := {}
    let mut execRefs : Std.HashSet String := {}
    let mut pq : Array String := #[pname]
    let mut ph : Nat := 0
    while ph < pq.size do
      let c := pq[ph]!
      ph := ph + 1
      if seenP.contains c then continue
      seenP := seenP.insert c
      if let some cd := defsByName[c]? then
        for nxt in cd.defConsts do
          if execDefNames.contains nxt then
            execRefs := execRefs.insert nxt
          else if propDefNames.contains nxt && !seenP.contains nxt then
            pq := pq.push nxt
    propDefClosure := propDefClosure.insert pname execRefs

  let isTargetPropDef (n : Name) : Bool := extracted.targetPropDefs.contains n
  let claimsResolved := (resolveNames (thms.map (·.name)) claims).1
  let claimSet : Std.HashSet String := claimsResolved.foldl (·.insert ·) {}

  -- 3. Map clean theorems to exec defs, running VC111 `T[d := f]` replacement check!
  let mut defToTheorems : Std.HashMap String (Array String) := {}
  let mut thmExecTargets : Std.HashMap String (Std.HashSet String) := {}
  let mut thmNonParamTargets : Std.HashMap String (Std.HashSet String) := {}
  let mut parametricSpecs : Array SeamParametricItem := #[]

  for r in cleanThms do
    let mut rawRefs : Std.HashSet String := {}
    for c in r.typeConsts do
      if execDefNames.contains c then
        rawRefs := rawRefs.insert c
      else if let some refs := propDefClosure[c]? then
        for er in refs.toList do
          rawRefs := rawRefs.insert er
    thmExecTargets := thmExecTargets.insert r.name rawRefs

    let mut nonParamRefs : Std.HashSet String := {}
    let mut paramForThisThm : Array String := #[]
    let thmTy? : Option Expr := (extracted.env.find? r.name.toName).map (·.type)
    for dname in rawRefs.toList.toArray.qsort (· < ·) do
      let shouldCheck := runParametricCheck && (reachableSet.contains dname || claimSet.contains r.name)
      let isParam ←
        if shouldCheck then
          match thmTy? with
          | some ty => Semantic.checkDefParametricIO extracted.env ty dname.toName isTargetPropDef
          | none => pure false
        else
          pure false
      if isParam then
        paramForThisThm := paramForThisThm.push dname
      else
        nonParamRefs := nonParamRefs.insert dname
        let prev := defToTheorems.getD dname #[]
        defToTheorems := defToTheorems.insert dname (prev.push r.name)
    thmNonParamTargets := thmNonParamTargets.insert r.name nonParamRefs
    if !paramForThisThm.isEmpty then
      parametricSpecs := parametricSpecs.push {
        theoremName := r.name
        module := r.module
        parametricDefs := paramForThisThm
      }

  -- 4. Classify every reachable executable def
  let mut trustEscapes : Array SeamEscapeItem := #[]
  let mut verifiedDefs : Array SeamBridgeItem := #[]
  let mut declaredPremises : Array SeamUncoveredItem := #[]
  let mut uncoveredDefs : Array SeamUncoveredItem := #[]

  for dname in reachable do
    let some d := defsByName[dname]? | continue
    let mut escReasons : Array String := #[]
    if d.isUnsafe then escReasons := escReasons.push "unsafe"
    if d.hasImplementedBy then escReasons := escReasons.push "@[implemented_by]"
    if d.hasExtern then escReasons := escReasons.push "@[extern]"
    if d.isOpaque then escReasons := escReasons.push "opaque/partial"

    let pathDisp := (shortestPath.getD dname #[dname]).map displayName
    let thmsForD := (defToTheorems.getD dname #[]).qsort (· < ·)

    if !escReasons.isEmpty then
      if matchesAllowedList dname allowedEscapes then
        declaredPremises := declaredPremises.push {
          defName := dname
          module := d.module
          callPath := pathDisp
        }
      else
        trustEscapes := trustEscapes.push {
          defName := dname
          module := d.module
          reasons := escReasons
          callPath := pathDisp
          theorems := thmsForD.extract 0 (min 5 thmsForD.size)
        }
    else if !thmsForD.isEmpty then
      verifiedDefs := verifiedDefs.push {
        defName := dname
        module := d.module
        theoremCount := thmsForD.size
        sampleTheorems := thmsForD.extract 0 (min 5 thmsForD.size)
        callPath := pathDisp
      }
    else if matchesAllowedList dname allowedPremises then
      declaredPremises := declaredPremises.push {
        defName := dname
        module := d.module
        callPath := pathDisp
      }
    else
      uncoveredDefs := uncoveredDefs.push {
        defName := dname
        module := d.module
        callPath := pathDisp
      }

  -- 5. Disconnected specs: clean non-private, non-instance theorems about target exec defs
  --    NONE of which are reachable from the execution entrypoint(s)
  let mut disconnectedSpecs : Array SeamDisconnectedItem := #[]
  if !resolvedEntries.isEmpty then
    for r in cleanThms do
      if r.isInstance || r.name.startsWith "_private." then continue
      let execRefs := thmExecTargets.getD r.name {}
      if !execRefs.isEmpty then
        let anyReachable := execRefs.toList.any fun d => reachableSet.contains d
        if !anyReachable then
          disconnectedSpecs := disconnectedSpecs.push {
            theoremName := r.name
            module := r.module
            unreachableDefs := execRefs.toList.toArray.qsort (· < ·)
          }

  -- 6. Verify declared `claims` from `lean-cut.toml`
  let thmByName : Std.HashMap String TheoremAudit :=
    thms.foldl (fun m r => m.insert r.name r) {}
  let allThmNames := thms.map (·.name)
  let mut claimStatuses : Array SeamClaimStatus := #[]
  let mut brokenClaimCount : Nat := 0
  for reqClaim in claims do
    let (resC, missC) := resolveNames allThmNames #[reqClaim]
    if !missC.isEmpty || resC.isEmpty then
      brokenClaimCount := brokenClaimCount + 1
      claimStatuses := claimStatuses.push {
        claim := reqClaim
        status := "MISSING"
        detail := "declared claim theorem not found in audited modules"
      }
    else
      for cname in resC do
        if badL1.contains cname then
          brokenClaimCount := brokenClaimCount + 1
          claimStatuses := claimStatuses.push {
            claim := cname
            status := "FAILED-L1"
            detail := "claim failed Level 1 audit (sorry/axiom/vacuous/tautology/self-identity)"
          }
        else
          let rawRefs := thmExecTargets.getD cname {}
          let nonParamRefs := thmNonParamTargets.getD cname {}
          let reachNonParam := nonParamRefs.toList.filter fun d => reachableSet.contains d
          if !rawRefs.isEmpty && nonParamRefs.isEmpty then
            brokenClaimCount := brokenClaimCount + 1
            claimStatuses := claimStatuses.push {
              claim := cname
              status := "PARAMETRIC"
              detail := "VC111: theorem holds for arbitrary replacement f of its exec def(s)"
            }
          else if !rawRefs.isEmpty && !resolvedEntries.isEmpty && reachNonParam.isEmpty then
            brokenClaimCount := brokenClaimCount + 1
            claimStatuses := claimStatuses.push {
              claim := cname
              status := "DISCONNECTED"
              detail := "claim does not cover any exec def reachable from entrypoints"
            }
          else
            let extra :=
              match thmByName[cname]? with
              | some r =>
                if !r.unusedPropBinders.isEmpty then s!" (warning: unused Prop {r.unusedPropBinders.toList})"
                else ""
              | none => ""
            claimStatuses := claimStatuses.push {
              claim := cname
              status := "STANDS"
              detail := s!"verified over {reachNonParam.length} reachable exec def(s){extra}"
            }

  let coverageTenths :=
    if reachable.isEmpty then 0
    else (verifiedDefs.size * 1000) / reachable.size

  let mut failReasons : Array String := #[]
  let mut warnReasons : Array String := #[]
  if !missingEntries.isEmpty then
    failReasons := failReasons.push s!"entrypoint(s) not found: {missingEntries.toList}"
  if resolvedEntries.isEmpty then
    failReasons := failReasons.push "no execution entrypoints found (pass --entry <DefName> or lean-cut.toml)"
  if !trustEscapes.isEmpty then
    failReasons := failReasons.push s!"{trustEscapes.size} reachable trust escape(s) (unsafe/@[implemented_by]/@[extern]/opaque)"
  if brokenClaimCount > 0 then
    failReasons := failReasons.push s!"{brokenClaimCount} declared claim(s) failed seam verification"
  if !resolvedEntries.isEmpty && !reachable.isEmpty && verifiedDefs.isEmpty && !cleanThms.isEmpty && declaredPremises.size < reachable.size then
    failReasons := failReasons.push "0 reachable executable defs are covered by any non-parametric clean theorem (total spec/exec disconnect)"
  if !parametricSpecs.isEmpty then
    let msg := s!"{parametricSpecs.size} theorem(s) are VC111-parametric in their exec def(s) (do not credit coverage)"
    if strictBoundary then failReasons := failReasons.push msg else warnReasons := warnReasons.push msg
  if !disconnectedSpecs.isEmpty then
    let msg := s!"{disconnectedSpecs.size} theorem(s) target executable defs unreachable from entrypoint(s)"
    if strictBoundary then failReasons := failReasons.push msg else warnReasons := warnReasons.push msg
  if !uncoveredDefs.isEmpty then
    let msg := s!"{uncoveredDefs.size} reachable executable def(s) have 0 covering theorems (undeclared premises)"
    if strictBoundary then failReasons := failReasons.push msg else warnReasons := warnReasons.push msg

  let verdict := if !failReasons.isEmpty then "FAIL" else if !warnReasons.isEmpty then "WARN" else "PASS"

  return {
    verdict := verdict
    entries := resolvedEntries
    missingEntries := missingEntries
    failReasons := failReasons
    warnReasons := warnReasons
    reachableExecDefs := reachable.size
    skippedProjFns := skippedProj
    verifiedCount := verifiedDefs.size
    declaredPremiseCount := declaredPremises.size
    trustEscapeCount := trustEscapes.size
    uncoveredCount := uncoveredDefs.size
    disconnectedCount := disconnectedSpecs.size
    parametricCount := parametricSpecs.size
    coverageTenths := coverageTenths
    trustEscapes := trustEscapes
    verifiedDefs := verifiedDefs
    declaredPremises := declaredPremises
    uncoveredDefs := uncoveredDefs
    disconnectedSpecs := disconnectedSpecs
    parametricSpecs := parametricSpecs
    claimStatuses := claimStatuses
  }

end LeanCut.Seam
