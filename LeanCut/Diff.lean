import Lean
import LeanCut.Types

open Lean

namespace LeanCut.Diff

private def toSet (xs : Array String) : Std.HashSet String :=
  xs.foldl (·.insert ·) {}

private def setDiffSorted (a b : Std.HashSet String) : Array String :=
  let arr := a.toList.toArray.filter fun x => !b.contains x
  arr.qsort (· < ·)

private def setInterSorted (a b : Std.HashSet String) : Array String :=
  let arr := a.toList.toArray.filter fun x => b.contains x
  arr.qsort (· < ·)

def compareCertificates (base head : AuditResult)
    (allowTypeChange : Bool := false) (allowRemoved : Bool := false)
    (allowBvDecide : Bool := false) (allowNativeDecide : Bool := false)
    (blowupFactor : Nat := 5) : DiffReport := Id.run do
  let allFpLens : Array Nat :=
    (base.theoremFingerprints.map (·.typeSha256.length)) ++
    (base.defFingerprints.map (·.bodySha256.length)) ++
    (head.theoremFingerprints.map (·.typeSha256.length)) ++
    (head.defFingerprints.map (·.bodySha256.length))
  let fpLenMismatch := match allFpLens[0]? with
    | some expected => allFpLens.any (· != expected)
    | none => false
  if base.schema != head.schema || fpLenMismatch then
    return {
      verdict := "FAIL"
      baseLabel := base.label
      headLabel := head.label
      baseSha256 := base.certificateSha256
      headSha256 := head.certificateSha256
      addedTheorems := #[]
      removedTheorems := #[]
      regressions := #[{
        tag := "SCHEMA-MISMATCH"
        detail := s!"incompatible report schemas or fingerprint formats (base={base.schema}, head={head.schema}); regenerate base report with the same lean-cut version"
      }]
      warnings := #[]
      improvements := #[]
    }

  let mut regressions : Array DiffItem := #[]
  let mut warnings : Array DiffItem := #[]
  let mut improvements : Array DiffItem := #[]

  let mut failSets : Array (String × Std.HashSet String × Std.HashSet String) := #[
    ("NEW-SORRY", toSet base.sorryHits, toSet head.sorryHits),
    ("NEW-CUSTOM-AXIOM", toSet (base.customAxiomHits.map (·.theoremName)), toSet (head.customAxiomHits.map (·.theoremName))),
    ("NEW-TRUST-LEAK", toSet (base.trustLeakHits.map (·.theoremName)), toSet (head.trustLeakHits.map (·.theoremName))),
    ("NEW-DEGEN-SPEC", toSet (base.degenSpecHits.map (·.theoremName)), toSet (head.degenSpecHits.map (·.theoremName))),
    ("NEW-SEMANTIC-VACUOUS", toSet (base.semanticVacuousHits.map (·.theoremName)), toSet (head.semanticVacuousHits.map (·.theoremName))),
    ("NEW-TAUTOLOGY", toSet base.semanticTautologyHits, toSet head.semanticTautologyHits),
    ("NEW-REDUNDANT-PROP", toSet (base.semanticRedundantHits.map (·.theoremName)), toSet (head.semanticRedundantHits.map (·.theoremName))),
    ("NEW-UNUSED-PROP", toSet (base.unusedExplicitProp.map (·.theoremName)), toSet (head.unusedExplicitProp.map (·.theoremName))),
    ("NEW-TRANSITIVE-UNUSED-PROP", toSet (base.transitiveUnusedExplicitProp.map (·.theoremName)), toSet (head.transitiveUnusedExplicitProp.map (·.theoremName)))
  ]
  if !allowNativeDecide then
    failSets := failSets.push ("NEW-NATIVE-DECIDE", toSet base.nativeDecideHits, toSet head.nativeDecideHits)
  if !allowBvDecide then
    failSets := failSets.push ("NEW-BV-DECIDE", toSet base.bvDecideHits, toSet head.bvDecideHits)

  for (tag, bs, hs) in failSets do
    for t in setDiffSorted hs bs do
      regressions := regressions.push { tag := tag, detail := displayName t }

  let fixSets : Array (String × Std.HashSet String × Std.HashSet String) := #[
    ("FIXED-SORRY", toSet base.sorryHits, toSet head.sorryHits),
    ("FIXED-UNUSED-PROP", toSet (base.unusedExplicitProp.map (·.theoremName)), toSet (head.unusedExplicitProp.map (·.theoremName))),
    ("FIXED-TRANSITIVE-UNUSED-PROP", toSet (base.transitiveUnusedExplicitProp.map (·.theoremName)), toSet (head.transitiveUnusedExplicitProp.map (·.theoremName))),
    ("FIXED-TYPECLASS", toSet (base.unusedImplicitProp.map (·.theoremName)), toSet (head.unusedImplicitProp.map (·.theoremName))),
    ("FIXED-TRANSITIVE-TYPECLASS", toSet (base.transitiveUnusedImplicitProp.map (·.theoremName)), toSet (head.transitiveUnusedImplicitProp.map (·.theoremName))),
    ("FIXED-SHORTCUT-PROOF", toSet (base.shortcutProofHits.map (·.theoremName)), toSet (head.shortcutProofHits.map (·.theoremName)))
  ]
  for (tag, bs, hs) in fixSets do
    for t in setDiffSorted bs hs do
      improvements := improvements.push { tag := tag, detail := displayName t }

  let warnSets : Array (String × Std.HashSet String × Std.HashSet String) := #[
    ("NEW-SELF-IDENTITY", toSet base.selfIdentityHits, toSet head.selfIdentityHits),
    ("NEW-UNUSED-TYPECLASS", toSet (base.unusedImplicitProp.map (·.theoremName)), toSet (head.unusedImplicitProp.map (·.theoremName))),
    ("NEW-TRANSITIVE-TYPECLASS", toSet (base.transitiveUnusedImplicitProp.map (·.theoremName)), toSet (head.transitiveUnusedImplicitProp.map (·.theoremName))),
    ("NEW-UNUSED-STRUCT-FIELD", toSet (base.structFieldHits.map (·.theoremName)), toSet (head.structFieldHits.map (·.theoremName))),
    ("NEW-SHORTCUT-PROOF", toSet (base.shortcutProofHits.map (·.theoremName)), toSet (head.shortcutProofHits.map (·.theoremName)))
  ]
  for (tag, bs, hs) in warnSets do
    for t in setDiffSorted hs bs do
      warnings := warnings.push { tag := tag, detail := displayName t }

  -- Seam regressions when both certificates include `seam`
  match base.seam, head.seam with
  | some bb, some hb =>
    let bEsc := toSet (bb.trustEscapes.map (·.defName))
    let hEsc := toSet (hb.trustEscapes.map (·.defName))
    for d in setDiffSorted hEsc bEsc do
      regressions := regressions.push { tag := "NEW-EXEC-TRUST-ESCAPE", detail := displayName d }
    for d in setDiffSorted bEsc hEsc do
      improvements := improvements.push { tag := "FIXED-EXEC-TRUST-ESCAPE", detail := displayName d }

    let bParam := toSet (bb.parametricSpecs.map (·.theoremName))
    let hParam := toSet (hb.parametricSpecs.map (·.theoremName))
    for t in setDiffSorted hParam bParam do
      regressions := regressions.push { tag := "NEW-PARAMETRIC-SPEC", detail := displayName t }
    for t in setDiffSorted bParam hParam do
      improvements := improvements.push { tag := "FIXED-PARAMETRIC-SPEC", detail := displayName t }

    let bDisc := toSet (bb.disconnectedSpecs.map (·.theoremName))
    let hDisc := toSet (hb.disconnectedSpecs.map (·.theoremName))
    for t in setDiffSorted hDisc bDisc do
      warnings := warnings.push { tag := "NEW-DISCONNECTED-SPEC", detail := displayName t }
    for t in setDiffSorted bDisc hDisc do
      improvements := improvements.push { tag := "FIXED-DISCONNECTED-SPEC", detail := displayName t }

    let bUncov := toSet (bb.uncoveredDefs.map (·.defName))
    let hUncov := toSet (hb.uncoveredDefs.map (·.defName))
    for d in setDiffSorted hUncov bUncov do
      warnings := warnings.push { tag := "NEW-UNCOVERED-EXEC", detail := displayName d }
    for d in setDiffSorted bUncov hUncov do
      improvements := improvements.push { tag := "COVERED-EXEC", detail := displayName d }

    for cs in hb.claimStatuses do
      if cs.status != "STANDS" then
        regressions := regressions.push { tag := "CLAIM-BROKEN", detail := s!"{displayName cs.claim} ({cs.status}: {cs.detail})" }

    -- Detect manifest drift: deleted claims, deleted refusals, or altered entrypoints (SW3b)
    let bClaims := toSet (bb.claimStatuses.map (·.claim))
    let hClaims := toSet (hb.claimStatuses.map (·.claim))
    for c in setDiffSorted bClaims hClaims do
      regressions := regressions.push { tag := "CLAIM-REMOVED", detail := displayName c }

    let bRefs := toSet (bb.refusalStatuses.map fun r => s!"{r.targetDef} := {r.badDef}")
    let hRefs := toSet (hb.refusalStatuses.map fun r => s!"{r.targetDef} := {r.badDef}")
    for r in setDiffSorted bRefs hRefs do
      regressions := regressions.push { tag := "REFUSAL-REMOVED", detail := r }

    let bEnt := toSet bb.entries
    let hEnt := toSet hb.entries
    if !(setDiffSorted bEnt hEnt).isEmpty || !(setDiffSorted hEnt bEnt).isEmpty then
      regressions := regressions.push {
        tag := "ENTRIES-CHANGED"
        detail := s!"{(bb.entries.map displayName).toList} -> {(hb.entries.map displayName).toList}"
      }

    for rs in hb.refusalStatuses do
      if rs.status == "INCONCLUSIVE" then
        warnings := warnings.push { tag := "REFUSAL-INCONCLUSIVE", detail := s!"{displayName rs.targetDef} := {displayName rs.badDef} ({rs.detail})" }
      else if rs.status == "BYPASSED" then
        regressions := regressions.push { tag := "REFUSAL-BYPASSED", detail := s!"{displayName rs.targetDef} := {displayName rs.badDef} ({rs.detail})" }
      else if rs.status != "REFUTED" then
        regressions := regressions.push { tag := "REFUSAL-FAILED", detail := s!"{displayName rs.targetDef} := {displayName rs.badDef} ({rs.status}: {rs.detail})" }

    if bb.strictBoundary && !hb.strictBoundary then
      regressions := regressions.push {
        tag := "STRICT-BOUNDARY-WEAKENED"
        detail := "strict_boundary changed from true to false"
      }

    let bAllowEsc := toSet bb.allowedEscapes
    let hAllowEsc := toSet hb.allowedEscapes
    for e in setDiffSorted hAllowEsc bAllowEsc do
      regressions := regressions.push { tag := "NEW-ALLOWED-ESCAPE", detail := displayName e }

    let bAllowPrem := toSet bb.allowedPremises
    let hAllowPrem := toSet hb.allowedPremises
    for p in setDiffSorted hAllowPrem bAllowPrem do
      warnings := warnings.push { tag := "NEW-ALLOWED-PREMISE", detail := displayName p }

    let collectSurvived (ms : Array AutoMutantSummary) : Std.HashSet String :=
      ms.foldl (fun acc m =>
        m.survivedMutants.foldl (fun acc2 mutLbl => acc2.insert s!"{displayName m.defName} := {mutLbl}") acc) {}
    let collectRefuted (ms : Array AutoMutantSummary) : Std.HashSet String :=
      ms.foldl (fun acc m =>
        m.refutedMutants.foldl (fun acc2 mutLbl => acc2.insert s!"{displayName m.defName} := {mutLbl}") acc) {}
    let bSurv := collectSurvived bb.autoMutantChecks
    let hSurv := collectSurvived hb.autoMutantChecks
    let hRef := collectRefuted hb.autoMutantChecks
    if !bb.autoMutantChecks.isEmpty && hb.autoMutantChecks.isEmpty then
      warnings := warnings.push {
        tag := "AUTO-SW4-SKIPPED"
        detail := "base seam included Auto-SW4 checks, but head omitted them (e.g. --no-semantic)"
      }
    else
      for x in setDiffSorted hSurv bSurv do
        warnings := warnings.push { tag := "NEW-AUTO-MUTANT-SURVIVED", detail := x }
      -- SW0: only credit FIXED when head actually kernel-REFUTED the previously surviving mutant!
      for x in setDiffSorted bSurv hSurv do
        if hRef.contains x then
          improvements := improvements.push { tag := "FIXED-AUTO-MUTANT-SURVIVED", detail := x }

    if hb.coverageTenths + 1 < bb.coverageTenths then
      warnings := warnings.push {
        tag := "BOUNDARY-COVERAGE-DROP"
        detail := s!"{fmtTenths bb.coverageTenths}% -> {fmtTenths hb.coverageTenths}%"
      }
  | some _, none =>
    regressions := regressions.push {
      tag := "SEAM-SECTION-REMOVED"
      detail := "base report included a seam section, but head omitted it"
    }
  | none, _ => pure ()

  -- Statement tampering, transitive spec-def drift (incl. def -> opaque), removed theorems, blowup regressions
  let bThms : Std.HashMap String TheoremFingerprint :=
    base.theoremFingerprints.foldl (fun m t => m.insert t.name t) {}
  let hThms : Std.HashMap String TheoremFingerprint :=
    head.theoremFingerprints.foldl (fun m t => m.insert t.name t) {}
  let bDefs : Std.HashMap String String :=
    base.defFingerprints.foldl (fun m d => m.insert d.name d.bodySha256) {}
  let hDefs : Std.HashMap String String :=
    head.defFingerprints.foldl (fun m d => m.insert d.name d.bodySha256) {}

  let bThmSet := toSet (base.theoremFingerprints.map (·.name))
  let hThmSet := toSet (head.theoremFingerprints.map (·.name))
  let removedThms := setDiffSorted bThmSet hThmSet
  let addedThms := setDiffSorted hThmSet bThmSet

  -- Seed directly changed or removed defs (catches body edits AND `def -> opaque` transitions)
  let mut directChangedDefs : Std.HashSet String := {}
  for (dname, hHash) in hDefs.toList do
    if let some bHash := bDefs[dname]? then
      if bHash != hHash then
        directChangedDefs := directChangedDefs.insert dname
  for (dname, _) in bDefs.toList do
    if !hDefs.contains dname then
      directChangedDefs := directChangedDefs.insert dname

  -- Propagate changed defs backward along `defFingerprints.deps` in O(V + E)
  -- so 2-hop / k-hop helper weakening (T -> Spec -> InnerLimit) is caught without bloating JSON!
  let mut revDefAdj : Std.HashMap String (Array String) := {}
  for d in head.defFingerprints do
    for dep in d.deps do
      let prev := revDefAdj.getD dep #[]
      revDefAdj := revDefAdj.insert dep (prev.push d.name)
  for d in base.defFingerprints do
    for dep in d.deps do
      let prev := revDefAdj.getD dep #[]
      revDefAdj := revDefAdj.insert dep (prev.push d.name)

  let mut changedDefs : Std.HashSet String := directChangedDefs
  let mut dQueue : Array String := directChangedDefs.toList.toArray
  let mut dqHead : Nat := 0
  while dqHead < dQueue.size do
    let cur := dQueue[dqHead]!
    dqHead := dqHead + 1
    for caller in revDefAdj.getD cur #[] do
      if !changedDefs.contains caller then
        changedDefs := changedDefs.insert caller
        dQueue := dQueue.push caller

  for t in removedThms do
    let item : DiffItem := { tag := "THEOREM-REMOVED", detail := displayName t }
    if allowRemoved then warnings := warnings.push item else regressions := regressions.push item

  for t in setInterSorted bThmSet hThmSet do
    let some bt := bThms[t]? | continue
    let some ht := hThms[t]? | continue
    if !bt.typeSha256.isEmpty && !ht.typeSha256.isEmpty && bt.typeSha256 != ht.typeSha256 then
      let item : DiffItem := {
        tag := "STATEMENT-CHANGED"
        detail := s!"{displayName t} ({takeStr bt.typeSha256 8} -> {takeStr ht.typeSha256 8})"
      }
      if allowTypeChange then warnings := warnings.push item else regressions := regressions.push item
    else
      let touched := (ht.specDefs.filter fun d => changedDefs.contains d).qsort (· < ·)
      if !touched.isEmpty then
        let touchedDisp := touched.map displayName
        let item : DiffItem := {
          tag := "SPEC-DEF-CHANGED"
          detail := s!"{displayName t} (defs changed: {touchedDisp.toList})"
        }
        if allowTypeChange then warnings := warnings.push item else regressions := regressions.push item

    let bRatTenths := (bt.treeNodes * 10) / max 1 bt.dagNodes
    let hRatTenths := (ht.treeNodes * 10) / max 1 ht.dagNodes
    if ht.treeNodes >= 5000 && bRatTenths > 0 && hRatTenths >= bRatTenths * blowupFactor then
      warnings := warnings.push {
        tag := "BLOWUP-REGRESSION"
        detail := s!"{displayName t} ({fmtTenths bRatTenths}x -> {fmtTenths hRatTenths}x, tree={ht.treeNodes})"
      }

  let verdict := if !regressions.isEmpty then "FAIL" else if !warnings.isEmpty then "WARN" else "PASS"
  return {
    verdict := verdict
    baseLabel := base.label
    headLabel := head.label
    baseSha256 := base.certificateSha256
    headSha256 := head.certificateSha256
    addedTheorems := addedThms.map displayName
    removedTheorems := removedThms.map displayName
    regressions := regressions
    warnings := warnings
    improvements := improvements
  }

/-- Normalize legacy certificate JSON objects (e.g. `v5`/`v6` reports that predate
    `shortcutProofHits`, `axiomCut`, or `seam.autoMutantChecks`) so `loadCertificateFile`
    succeeds and `compareCertificates` emits a clean `SCHEMA-MISMATCH` diagnostic. -/
private def normalizeLegacyCertJson (j : Json) : Json :=
  match j with
  | .obj _ =>
    let j1 := match j.getObjVal? "shortcutProofHits" with
      | .ok _ => j
      | .error _ => j.setObjVal! "shortcutProofHits" (Json.arr #[])
    let j2 := match j1.getObjVal? "axiomCut" with
      | .ok _ => j1
      | .error _ => j1.setObjVal! "axiomCut" (Json.arr #[])
    match j2.getObjVal? "seam" with
    | .ok seamObj@(.obj _) =>
      let seam1 := match seamObj.getObjVal? "autoMutantChecks" with
        | .ok _ => seamObj
        | .error _ => seamObj.setObjVal! "autoMutantChecks" (Json.arr #[])
      j2.setObjVal! "seam" seam1
    | _ => j2
  | other => other

def loadCertificateFile (path : System.FilePath) : IO AuditResult := do
  let content ← IO.FS.readFile path
  match Json.parse content with
  | .error e => throw <| IO.userError s!"{path}: invalid JSON: {e}"
  | .ok j =>
    match fromJson? (α := AuditResult) (normalizeLegacyCertJson j) with
    | .error e => throw <| IO.userError s!"{path}: invalid lean-cut certificate: {e}"
    | .ok cert => pure cert

end LeanCut.Diff
