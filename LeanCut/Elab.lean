import Lean
import LeanCut.Types
import LeanCut.Kernel
import LeanCut.Graph
import LeanCut.Seam

open Lean Elab Command Meta

namespace LeanCut.Elab

declare_syntax_cat leanCutRefusal
syntax ident " := " ident : leanCutRefusal

declare_syntax_cat leanCutClause
syntax ident " := " "[" ident,* "]" : leanCutClause
syntax ident " := " "[" leanCutRefusal,* "]" : leanCutClause
syntax ident " := " ident : leanCutClause

/-- Typed in-Lean Seam Root command (`SW3b` + `SW6`):
    Declares `entries`, `claims`, `refusals` (`RealDef := BadStub`), and `premises` directly
    inside a Lean module so the Lean compiler checks every name and refusal type compatibility
    during `lake build`, then runs the `LeanCut` audit + seam cut on the live `Environment`.
    Uses `ident` clause keys so it introduces zero global Lean keywords.

    Example:
    ```lean
    #lean_cut_seam
      entries  := [MyApp.main]
      claims   := [MyApp.soundness]
      refusals := [MyApp.coreStep := MyApp.zeroStub]
      premises := [MyApp.parseInput]
      strict_boundary := true
    ```
-/
syntax (name := leanCutSeamCmd) "#lean_cut_seam" leanCutClause* : command

private def resolveConstIdent (idStx : TSyntax `ident) : CommandElabM Name :=
  liftTermElabM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo idStx

private def checkRefusalTypesElab (realStx badStx : TSyntax `ident) (realName badName : Name)
    : CommandElabM Unit := do
  liftTermElabM do
    let env ← getEnv
    let some rCi := env.find? realName
      | throwErrorAt realStx "lean-cut: constant `{realName}` not found in environment"
    let some bCi := env.find? badName
      | throwErrorAt badStx "lean-cut: constant `{badName}` not found in environment"
    if rCi.levelParams.length != bCi.levelParams.length then
      throwErrorAt badStx
        "lean-cut: refusal `{realName} := {badName}` has mismatched universe arity ({rCi.levelParams.length} vs {bCi.levelParams.length})"
    let us := rCi.levelParams.map Level.param
    let rTy := rCi.type
    let bTy := bCi.type.instantiateLevelParams bCi.levelParams us
    if !(← isDefEq rTy bTy) then
      throwErrorAt badStx
        "lean-cut: refusal `{realName} := {badName}` type mismatch:\n  target: {rTy}\n  stub:   {bTy}"

@[command_elab leanCutSeamCmd]
def elabLeanCutSeam : CommandElab := fun stx => do
  let clauses := stx[1].getArgs
  let mut entryList : Array Name := #[]
  let mut claimList : Array Name := #[]
  let mut refusalList : Array (Name × Name) := #[]
  let mut premiseList : Array Name := #[]
  let mut escapeList : Array Name := #[]
  let mut modList : Array Name := #[]
  let mut strictB : Bool := false

  for cl in clauses do
    match cl with
    | `(leanCutClause| $key:ident := [$ids:ident,*]) =>
      match key.getId.toString with
      | "entries" =>
        for id in ids.getElems do entryList := entryList.push (← resolveConstIdent id)
      | "claims" =>
        for id in ids.getElems do claimList := claimList.push (← resolveConstIdent id)
      | "premises" =>
        for id in ids.getElems do premiseList := premiseList.push (← resolveConstIdent id)
      | "escapes" =>
        for id in ids.getElems do escapeList := escapeList.push (← resolveConstIdent id)
      | "modules" =>
        for id in ids.getElems do modList := modList.push id.getId
      | "refusals" =>
        if !ids.getElems.isEmpty then
          throwErrorAt key "lean-cut: `refusals` entries must have form `TargetDef := BadStub`"
      | other => throwErrorAt key s!"lean-cut: unknown `#lean_cut_seam` clause `{other}`"
    | `(leanCutClause| $key:ident := [$refs:leanCutRefusal,*]) =>
      if key.getId.toString != "refusals" then
        throwErrorAt key s!"lean-cut: only `refusals` accepts `Target := BadStub` pairs, got `{key.getId}`"
      for r in refs.getElems do
        match r with
        | `(leanCutRefusal| $realId:ident := $badId:ident) =>
          let rName ← resolveConstIdent realId
          let bName ← resolveConstIdent badId
          checkRefusalTypesElab realId badId rName bName
          refusalList := refusalList.push (rName, bName)
        | _ => throwErrorAt r "lean-cut: malformed refusal clause"
    | `(leanCutClause| $key:ident := $val:ident) =>
      if key.getId.toString != "strict_boundary" then
        throwErrorAt key s!"lean-cut: unknown scalar clause `{key.getId}` (expected `strict_boundary`)"
      match val.getId.toString with
      | "true" => strictB := true
      | "false" => strictB := false
      | other => throwErrorAt val s!"lean-cut: expected `true` or `false`, got `{other}`"
    | _ => throwErrorAt cl "lean-cut: unsupported `#lean_cut_seam` clause"

  let env ← getEnv
  let mainMod := env.header.mainModule
  if modList.isEmpty then
    modList := #[mainMod]
    for n in entryList ++ claimList do
      if let some idx := env.getModuleIdxFor? n then
        if h : idx.toNat < env.header.moduleNames.size then
          let mn := env.header.moduleNames[idx.toNat]
          if !modList.contains mn then
            modList := modList.push mn

  let extracted ← liftIO <| Kernel.extractFromEnv env modList
    (includeMainModule := true) (runSemantic := true) (includeAux := false)
  let audit := Graph.analyze extracted { label := mainMod.toString, runSemantic := true }
  let refusalStrs := refusalList.map fun (r, b) => s!"{r} := {b}"
  let seam ← liftIO <| Seam.analyzeSeam extracted audit
    (entryList.map (·.toString))
    (claimList.map (·.toString))
    refusalStrs
    (premiseList.map (·.toString))
    (escapeList.map (·.toString))
    (strictBoundary := strictB)
    (runParametricCheck := true)
  let audit := Graph.withComputedCertificateSha256 { audit with seam := some seam }

  let mut lines : Array String := #[
    s!"[lean-cut] {mainMod} | Audit: {audit.verdict} | Seam: {seam.verdict} | Cert: {takeStr audit.certificateSha256 16}...",
    s!"  Reachable exec defs: {seam.reachableExecDefs} | Verified: {seam.verifiedCount} ({fmtTenths seam.coverageTenths}%) | Declared premises: {seam.declaredPremiseCount} | Escapes: {seam.trustEscapeCount} | Uncovered: {seam.uncoveredCount} | Parametric: {seam.parametricCount}"
  ]
  for cs in seam.claimStatuses do
    lines := lines.push s!"  claim [{cs.status}] {displayName cs.claim}: {cs.detail}"
  for rs in seam.refusalStatuses do
    lines := lines.push s!"  refusal [{rs.status}] {displayName rs.targetDef} := {displayName rs.badDef}: {rs.detail}"
  for am in seam.autoMutantChecks do
    if !am.survivedMutants.isEmpty then
      lines := lines.push s!"  auto-sw4 [SURVIVED] {displayName am.defName}: {am.survivedMutants.toList}"
  let summary := String.intercalate "\n" lines.toList

  let allFails := audit.failReasons ++ seam.failReasons
  if !allFails.isEmpty then
    throwError "{summary}\nFailures:\n  - {String.intercalate "\n  - " allFails.toList}"
  else
    logInfo summary

end LeanCut.Elab
