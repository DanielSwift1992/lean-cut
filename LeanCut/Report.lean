import LeanCut.Types

namespace LeanCut.Report

private def sep : String := String.ofList (List.replicate 78 '=')

def printAuditReport (res : AuditResult) : IO Unit := do
  IO.println s!"\n{sep}"
  IO.println s!"LEAN-CUT KERNEL AUDIT: {res.label}"
  IO.println sep
  IO.println s!"Verdict: {res.verdict}  |  Cut Certificate SHA-256: {takeStr res.certificateSha256 16}..."
  IO.println s!"Items: {res.rawItemCount}  |  Theorems: {res.theoremCount}  |  Defs: {res.defCount}  |  Declared axioms: {res.declaredAxiomCount}"
  if !res.failReasons.isEmpty then
    IO.println s!"  FAIL reasons: {String.intercalate "; " res.failReasons.toList}"
  if !res.warnReasons.isEmpty then
    IO.println s!"  WARN reasons: {String.intercalate "; " res.warnReasons.toList}"

  IO.println "\n[PRICE] WHAT STANDS IF YOU DROP X"
  if res.priceLedger.isEmpty then
    IO.println s!"    All {res.theoremCount} theorem(s) stand on zero axioms and zero runtime escapes."
  else
    for row in res.priceLedger do
      let topS :=
        if row.topLevelFalls.isEmpty then ""
        else s!"  (e.g. {String.intercalate ", " (row.topLevelFalls.map displayName).toList})"
      IO.println s!"    - drop {row.dependency} [{row.category}]: {row.fallsCount} fall, {row.standsCount} stand{topS}"
  let interestingCuts := res.axiomCut.filter fun c => c.inheritedCount > 0 || c.phantomRootCount > 0
  if !interestingCuts.isEmpty then
    IO.println "\n[AXIOM-CUT] LOCAL AXIOM ROOTS & PHANTOM CASCADES"
    for c in interestingCuts do
      let phTag := if c.phantomRootCount > 0 then s!"  |  PHANTOM ROOTS (removable by shortcut): {c.phantomRootCount}" else ""
      IO.println s!"    * {c.axiomName}: {c.totalAffected} total ({c.inheritedCount} inherited from {c.rootCount} local root(s)){phTag}"
      for r in c.topRoots.extract 0 (min 4 c.topRoots.size) do
        let tag := match r.shortcutTactic with
          | some tac => s!"  [PHANTOM: `{tac}` drops {c.axiomName}!]"
          | none => ""
        IO.println s!"        - {displayName r.theoremName} ({r.module}): feeds {r.downstreamAffected} downstream{tag}"

  IO.println "\n[LEVEL 1] SPEC DEGENERACY, SEMANTIC CUT & TRUST BOUNDARY"
  let axPairs := res.axiomFootprint.map fun a => s!"{a.axiomName}={a.count}"
  IO.println s!"    Axiom footprint across {res.theoremCount} theorems: [{String.intercalate ", " axPairs.toList}]"
  IO.println s!"    sorryAx leaks: {res.sorryHits.size}"
  for t in res.sorryHits.extract 0 (min 10 res.sorryHits.size) do
    IO.println s!"      ! SORRY: {displayName t}"
  IO.println s!"    Custom/non-standard axioms: {res.customAxiomHits.size}"
  for h in res.customAxiomHits.extract 0 (min 10 res.customAxiomHits.size) do
    IO.println s!"      ! CUSTOM AXIOM {h.axioms.toList}: {displayName h.theoremName} ({h.module})"
  IO.println s!"    native_decide / trustCompiler: {res.nativeDecideHits.size}"
  for t in res.nativeDecideHits.extract 0 (min 10 res.nativeDecideHits.size) do
    IO.println s!"      ! NATIVE-DECIDE: {displayName t}"
  if !res.bvDecideHits.isEmpty then
    IO.println s!"    bv_decide native axioms: {res.bvDecideHits.size}"
    for t in res.bvDecideHits.extract 0 (min 10 res.bvDecideHits.size) do
      IO.println s!"      ! BV-DECIDE: {displayName t}"
  IO.println s!"    unsafe / @[implemented_by] / @[extern] leaks: {res.trustLeakHits.size}"
  for h in res.trustLeakHits.extract 0 (min 10 res.trustLeakHits.size) do
    IO.println s!"      ! TRUST-LEAK: {displayName h.theoremName} ({h.module}): {String.intercalate ", " h.leaks.toList}"
  IO.println s!"    Theorems relying on collapsed/degenerate spec defs: {res.degenSpecHits.size}"
  for h in res.degenSpecHits.extract 0 (min 15 res.degenSpecHits.size) do
    IO.println s!"      ! DEGEN-SPEC: {displayName h.theoremName} ({h.module}): {String.intercalate ", " h.defs.toList}"
  IO.println s!"    Semantically vacuous premises (kernel proved ∀ x, ¬P x): {res.semanticVacuousHits.size}"
  for h in res.semanticVacuousHits.extract 0 (min 15 res.semanticVacuousHits.size) do
    let vc := if h.core.isEmpty then "" else s!"  [minimal contradictory core={h.core.toList}]"
    IO.println s!"      ! SEMANTIC-VACUOUS: {displayName h.theoremName} ({h.module}){vc}"
  IO.println s!"    Tautological goals (kernel proved Q without explicit Prop premises): {res.semanticTautologyHits.size}"
  for t in res.semanticTautologyHits.extract 0 (min 15 res.semanticTautologyHits.size) do
    IO.println s!"      ! TAUTOLOGY-GOAL: {displayName t}"
  IO.println s!"    Semantically redundant Prop hypotheses (VC111 joint minimal core): {res.semanticRedundantHits.size}"
  for h in res.semanticRedundantHits.extract 0 (min 15 res.semanticRedundantHits.size) do
    let detail :=
      if h.vc111Overlap then
        s!"leave-one-out={h.redundant.toList}, jointly_droppable={h.jointlyDroppable.toList}, minimal_core={h.minimalCore.toList}  [VC111-OVERLAP: do NOT drop all simultaneously]"
      else
        s!"jointly_droppable={h.jointlyDroppable.toList}, minimal_core={h.minimalCore.toList}"
    IO.println s!"      ! SEMANTIC-REDUNDANT: {displayName h.theoremName} ({h.module}): {detail}"
  if !res.selfIdentityHits.isEmpty then
    IO.println s!"    Syntactic self-identity goals (e = e / e ↔ e / True): {res.selfIdentityHits.size}"
    for t in res.selfIdentityHits.extract 0 (min 15 res.selfIdentityHits.size) do
      IO.println s!"      ~ SELF-IDENTITY: {displayName t}"
  if !res.falseElimUnusedHits.isEmpty then
    IO.println s!"    Vacuous False.elim ignoring an explicit Prop hypothesis: {res.falseElimUnusedHits.size}"
    for h in res.falseElimUnusedHits.extract 0 (min 10 res.falseElimUnusedHits.size) do
      IO.println s!"      ! VACUOUS-BYPASS: {displayName h.theoremName} (unused Prop: {h.unused.toList})"

  IO.println "\n[LEVEL 2] BINDER LIVENESS, TYPECLASSES & STRUCT FIELDS"
  IO.println s!"    Unused EXPLICIT Prop hypotheses: {res.unusedExplicitProp.size} / {res.theoremCount}"
  for h in res.unusedExplicitProp.extract 0 (min 20 res.unusedExplicitProp.size) do
    let mut flags : Array String := #[]
    if !h.deadBinding.isEmpty then flags := flags.push s!"dead-binding={h.deadBinding.toList}"
    if h.usesFalseElim then flags := flags.push "False.elim"
    if h.isTrivialBody then flags := flags.push "trivial-body"
    let flagS := if flags.isEmpty then "" else s!"  [{String.intercalate ", " flags.toList}]"
    IO.println s!"      - {displayName h.theoremName} ({h.module}): unused Prop = {h.unused.toList}{flagS}"
  if !res.transitiveUnusedExplicitProp.isEmpty then
    IO.println s!"    Transitively unused EXPLICIT Prop hypotheses: {res.transitiveUnusedExplicitProp.size}"
    for h in res.transitiveUnusedExplicitProp.extract 0 (min 15 res.transitiveUnusedExplicitProp.size) do
      let desc := String.intercalate ", " <| (h.entries.map fun e => s!"{e.binder} via {(e.via.map displayName).toList}").toList
      IO.println s!"      - [TRANSITIVE] {displayName h.theoremName} ({h.module}): {desc}"
  IO.println s!"    Unused IMPLICIT/typeclass Prop binders (theorems): {res.unusedImplicitProp.size} / {res.theoremCount}"
  for h in res.unusedImplicitProp.extract 0 (min 15 res.unusedImplicitProp.size) do
    IO.println s!"      ~ (typeclass/imp) {displayName h.theoremName} ({h.module}): {h.unused.toList}"
  if res.unusedImplicitProp.size > 15 then
    IO.println s!"      ... and {res.unusedImplicitProp.size - 15} more"
  if !res.transitiveUnusedImplicitProp.isEmpty then
    IO.println s!"    Transitively unused Prop typeclasses (multi-hop dead chains): {res.transitiveUnusedImplicitProp.size}"
    for h in res.transitiveUnusedImplicitProp.extract 0 (min 15 res.transitiveUnusedImplicitProp.size) do
      let desc := String.intercalate ", " <| (h.entries.map fun e => s!"{e.binder} via {(e.via.map displayName).toList}").toList
      IO.println s!"      ~ [TRANSITIVE] {displayName h.theoremName} ({h.module}): {desc}"
  if !res.unusedInstanceProp.isEmpty then
    IO.println s!"    Unused Prop typeclasses on `instance` decls (info, possible search guards): {res.unusedInstanceProp.size}"
    for h in res.unusedInstanceProp.extract 0 (min 10 res.unusedInstanceProp.size) do
      IO.println s!"      i (instance-guard?) {displayName h.theoremName} ({h.module}): {h.unused.toList}"
  IO.println s!"    Structure binders with unused fields in proof: {res.structFieldHits.size}"
  for h in res.structFieldHits.extract 0 (min 15 res.structFieldHits.size) do
    IO.println s!"      ~ {displayName h.theoremName} ({h.binder} : {h.structName}): used={h.used.toList}  UNUSED={h.unused.toList}"

  IO.println "\n[LEVEL 3] PROOF TERM SIZE & DEPENDENCY GRAPH"
  IO.println s!"    Total DAG nodes: {res.totalDag}  |  Total tree nodes: {res.totalTree}  |  Global ratio: {fmtTenths res.globalRatioTenths}x"
  if !res.shortcutProofHits.isEmpty then
    IO.println s!"    Kernel-verified shorter / axiom-lighter proofs (SHORTCUT-PROOF): {res.shortcutProofHits.size}"
    for h in res.shortcutProofHits.extract 0 (min 20 res.shortcutProofHits.size) do
      let ratioS := if h.shortcutDag > 0 && h.origDag > h.shortcutDag then
        s!" ({fmtTenths ((h.origDag * 10) / h.shortcutDag)}x smaller)"
      else ""
      let dropS := if h.droppedAxioms.isEmpty then "" else s!"  [drops axioms: {h.droppedAxioms.toList}]"
      IO.println s!"      ~ SHORTCUT-PROOF: {displayName h.theoremName} ({h.module}): `{h.tactic}` DAG {h.origDag} -> {h.shortcutDag}{ratioS}{dropS}"
    if res.shortcutProofHits.size > 20 then
      IO.println s!"      ... and {res.shortcutProofHits.size - 20} more"
  if !res.topBlowups.isEmpty then
    IO.println "    Top blowup ratios (DAG >= 50) + hotspot subterm:"
    for b in res.topBlowups do
      let hotS := match b.hotSubterm with
        | some h => s!"  hotspot: {h.head} (size={h.subtreeNodes}, parents={h.directParents})"
        | none => ""
      IO.println s!"      - {displayName b.theoremName}: {fmtTenths b.ratioTenths}x (tree={b.treeNodes} vs DAG={b.dagNodes}){hotS}"
  IO.println s!"    Internal theorem edges: {res.internalEdges}  |  SCC rings (>1): {res.sccRings}  |  Max rank: {res.maxRank}"
  IO.println s!"    Top-level theorems (in-deg 0): {res.rootCount}  |  Isolated leaves: {res.isolatedCount}"
  if !res.topBottlenecks.isEmpty then
    IO.println "    Top load-bearing bottleneck lemmas (transitive dependents):"
    for b in res.topBottlenecks.extract 0 (min 8 res.topBottlenecks.size) do
      IO.println s!"      - {displayName b.theoremName}: supports {b.downstream} downstream (direct={b.directDependents}, rank={b.rank})"

def printSeamReport (s : SeamReport) : IO Unit := do
  IO.println s!"\n{sep}"
  IO.println "EXECUTION-TO-PROOF SEAM CUT"
  IO.println sep
  IO.println s!"Seam Verdict: {s.verdict}  |  Entries: {(s.entries.map displayName).toList}"
  IO.println s!"Reachable exec defs: {s.reachableExecDefs}  |  Verified: {s.verifiedCount} ({fmtTenths s.coverageTenths}%)  |  Declared premises: {s.declaredPremiseCount}  |  Trust escapes: {s.trustEscapeCount}  |  Uncovered: {s.uncoveredCount}  |  Disconnected: {s.disconnectedCount}  |  Parametric specs: {s.parametricCount}"
  if !s.failReasons.isEmpty then
    IO.println s!"  FAIL reasons: {String.intercalate "; " s.failReasons.toList}"
  if !s.warnReasons.isEmpty then
    IO.println s!"  WARN reasons: {String.intercalate "; " s.warnReasons.toList}"

  if !s.claimStatuses.isEmpty then
    IO.println "\n[CLAIMS] Declared publication-root theorems:"
    for cs in s.claimStatuses do
      let mark := if cs.status == "STANDS" then "+" else "!"
      IO.println s!"    {mark} [{cs.status}] {displayName cs.claim}: {cs.detail}"

  if !s.refusalStatuses.isEmpty then
    IO.println "\n[REFUSALS] SW4 nearby incompatible constructions (realDef := badStub):"
    for rs in s.refusalStatuses do
      let mark := if rs.status == "REFUTED" then "+" else if rs.status == "INCONCLUSIVE" then "~" else "!"
      IO.println s!"    {mark} [{rs.status}] {displayName rs.targetDef} := {displayName rs.badDef}: {rs.detail}"

  if !s.autoMutantChecks.isEmpty then
    IO.println "\n[AUTO-SW4] AUTOMATIC DEGENERATE MUTANT PROBES (zero-config spec identification):"
    for am in s.autoMutantChecks do
      let mark := if !am.survivedMutants.isEmpty then "~" else "+"
      let survS := if am.survivedMutants.isEmpty then "" else s!"  SURVIVED={am.survivedMutants.toList}"
      let refS := if am.refutedMutants.isEmpty then "" else s!"  refuted={am.refutedMutants.toList}"
      let incS := if am.inconclusiveMutants.isEmpty then "" else s!"  inconclusive={am.inconclusiveMutants.toList}"
      IO.println s!"    {mark} {displayName am.defName} ({am.coveringCount} thm(s)):{survS}{refS}{incS}"

  if !s.trustEscapes.isEmpty then
    IO.println "\n[EXEC-TRUST-ESCAPE] Reachable runtime escapes on the execution path:"
    for item in s.trustEscapes.extract 0 (min 20 s.trustEscapes.size) do
      let pathS := String.intercalate " -> " item.callPath.toList
      IO.println s!"    ! {displayName item.defName} ({String.intercalate ", " item.reasons.toList})  path: {pathS}"

  if !s.parametricSpecs.isEmpty then
    IO.println "\n[PARAMETRIC-SPEC] VC111 theorems provable for arbitrary f (do NOT credit coverage):"
    for item in s.parametricSpecs.extract 0 (min 20 s.parametricSpecs.size) do
      let defsS := String.intercalate ", " (item.parametricDefs.map displayName).toList
      IO.println s!"    ! {displayName item.theoremName} ({item.module}) is parametric in: [{defsS}]"

  if !s.verifiedDefs.isEmpty then
    IO.println s!"\n[VERIFIED-BRIDGE] Reachable exec defs covered by non-parametric clean theorems ({s.verifiedDefs.size}):"
    for item in s.verifiedDefs.extract 0 (min 15 s.verifiedDefs.size) do
      let sample := String.intercalate ", " (item.sampleTheorems.extract 0 (min 3 item.sampleTheorems.size) |>.map displayName).toList
      let premTag :=
        if item.unconditionalCount > 0 then ""
        else if !item.actingPremises.isEmpty then s!"  [conditional: requires {item.actingPremises.toList}]"
        else ""
      IO.println s!"    + {displayName item.defName} ({item.theoremCount} thm(s), e.g. {sample}){premTag}"
    if s.verifiedDefs.size > 15 then
      IO.println s!"    ... and {s.verifiedDefs.size - 15} more"

  if !s.declaredPremises.isEmpty then
    IO.println s!"\n[DECLARED-PREMISE] Reachable premises explicitly named in lean-cut.toml ({s.declaredPremises.size}):"
    for item in s.declaredPremises.extract 0 (min 20 s.declaredPremises.size) do
      let pathS := String.intercalate " -> " item.callPath.toList
      IO.println s!"    = {displayName item.defName}  path: {pathS}"

  if !s.uncoveredDefs.isEmpty then
    IO.println s!"\n[UNCOVERED-EXEC] Undeclared unverified premises reachable from entrypoint ({s.uncoveredDefs.size}):"
    for item in s.uncoveredDefs.extract 0 (min 20 s.uncoveredDefs.size) do
      let pathS := String.intercalate " -> " item.callPath.toList
      IO.println s!"    ~ {displayName item.defName}  path: {pathS}"
    if s.uncoveredDefs.size > 20 then
      IO.println s!"    ... and {s.uncoveredDefs.size - 20} more"

  if !s.disconnectedSpecs.isEmpty then
    IO.println s!"\n[DISCONNECTED-SPEC] Clean theorems targeting exec defs unreachable from entrypoint ({s.disconnectedSpecs.size}):"
    for item in s.disconnectedSpecs.extract 0 (min 20 s.disconnectedSpecs.size) do
      let defsS := String.intercalate ", " (item.unreachableDefs.extract 0 (min 4 item.unreachableDefs.size) |>.map displayName).toList
      IO.println s!"    ? {displayName item.theoremName} ({item.module}) -> unreachable defs: [{defsS}]"

def buildAuditMarkdown (res : AuditResult) : String := Id.run do
  let mut lines : Array String := #[
    s!"# lean-cut Certificate: {res.label}",
    "",
    s!"- **Verdict:** `{res.verdict}`",
    s!"- **Certificate SHA-256:** `{res.certificateSha256}`",
    s!"- **Audited:** {res.theoremCount} theorems, {res.defCount} definitions, {res.declaredAxiomCount} declared axioms",
    s!"- **Kernel Blowup:** {res.totalDag} DAG nodes -> {res.totalTree} tree nodes ({fmtTenths res.globalRatioTenths}x)",
    ""
  ]
  if !res.failReasons.isEmpty then
    lines := lines.push "## Gate Failures"
    for x in res.failReasons do lines := lines.push s!"- {x}"
    lines := lines.push ""
  if !res.warnReasons.isEmpty then
    lines := lines.push "## Warnings"
    for x in res.warnReasons do lines := lines.push s!"- {x}"
    lines := lines.push ""
  if !res.shortcutProofHits.isEmpty then
    lines := lines.push "## Shortcut Proofs (Kernel-Verified)"
    for h in res.shortcutProofHits.extract 0 (min 20 res.shortcutProofHits.size) do
      let dropS := if h.droppedAxioms.isEmpty then "" else s!" (drops `{h.droppedAxioms.toList}`)"
      lines := lines.push s!"- `SHORTCUT-PROOF`: `{displayName h.theoremName}` -> `{h.tactic}` (DAG {h.origDag} -> {h.shortcutDag}){dropS}"
    lines := lines.push ""
  if !res.priceLedger.isEmpty then
    lines := lines.push "## What Stands If You Drop X"
    lines := lines.push ""
    lines := lines.push "| Dependency | Category | Falls | Stands |"
    lines := lines.push "| --- | --- | ---: | ---: |"
    for row in res.priceLedger do
      lines := lines.push s!"| `{row.dependency}` | {row.category} | {row.fallsCount} | {row.standsCount} |"
    lines := lines.push ""
  let mdCuts := res.axiomCut.filter fun c => c.phantomRootCount > 0 || c.inheritedCount > 0
  if !mdCuts.isEmpty then
    lines := lines.push "## Axiom Cut (Local Roots & Phantom Cascades)"
    for c in mdCuts do
      lines := lines.push s!"- `{c.axiomName}`: {c.totalAffected} total ({c.inheritedCount} inherited from {c.rootCount} local roots, {c.phantomRootCount} phantom)"
      for r in c.topRoots.extract 0 (min 3 c.topRoots.size) do
        let ph := match r.shortcutTactic with | some tac => s!" (**PHANTOM**: `{tac}` drops `{c.axiomName}`)" | none => ""
        lines := lines.push s!"  - `{displayName r.theoremName}`: feeds {r.downstreamAffected} downstream{ph}"
    lines := lines.push ""
  if let some s := res.seam then
    lines := lines.push "## Execution-to-Proof Seam Cut"
    lines := lines.push ""
    lines := lines.push s!"- **Seam Verdict:** `{s.verdict}`"
    lines := lines.push s!"- **Entrypoints:** `{(s.entries.map displayName).toList}`"
    lines := lines.push s!"- **Coverage:** {s.verifiedCount} / {s.reachableExecDefs} reachable exec defs ({fmtTenths s.coverageTenths}%)"
    lines := lines.push s!"- **Declared Premises:** {s.declaredPremiseCount} | **Trust Escapes:** {s.trustEscapeCount} | **Uncovered:** {s.uncoveredCount} | **Disconnected:** {s.disconnectedCount} | **Parametric Specs:** {s.parametricCount}"
    lines := lines.push ""
    for cs in s.claimStatuses do
      lines := lines.push s!"- `CLAIM-{cs.status}`: `{displayName cs.claim}` ({cs.detail})"
    for rs in s.refusalStatuses do
      lines := lines.push s!"- `REFUSAL-{rs.status}`: `{displayName rs.targetDef} := {displayName rs.badDef}` ({rs.detail})"
    for am in s.autoMutantChecks do
      if !am.survivedMutants.isEmpty then
        lines := lines.push s!"- `AUTO-MUTANT-SURVIVED`: `{displayName am.defName}` ({am.coveringCount} thm(s)) admits `{am.survivedMutants.toList}`"
    for item in s.trustEscapes.extract 0 (min 20 s.trustEscapes.size) do
      lines := lines.push s!"- `EXEC-TRUST-ESCAPE`: `{displayName item.defName}` ({String.intercalate ", " item.reasons.toList}) via `{String.intercalate " -> " item.callPath.toList}`"
    for item in s.parametricSpecs.extract 0 (min 20 s.parametricSpecs.size) do
      lines := lines.push s!"- `PARAMETRIC-SPEC`: `{displayName item.theoremName}` parametric in `[{(item.parametricDefs.map displayName).toList}]`"
    for item in s.disconnectedSpecs.extract 0 (min 20 s.disconnectedSpecs.size) do
      lines := lines.push s!"- `DISCONNECTED-SPEC`: `{displayName item.theoremName}` -> unreachable `[{(item.unreachableDefs.map displayName).toList}]`"
    for item in s.uncoveredDefs.extract 0 (min 20 s.uncoveredDefs.size) do
      lines := lines.push s!"- `UNCOVERED-EXEC`: `{displayName item.defName}` via `{String.intercalate " -> " item.callPath.toList}`"
    lines := lines.push ""
  return String.intercalate "\n" lines.toList

def printDiffReport (d : DiffReport) : IO Unit := do
  IO.println s!"\n{sep}"
  IO.println s!"LEAN-CUT DIFF: {d.baseLabel}  ->  {d.headLabel}"
  IO.println sep
  IO.println s!"Verdict: {d.verdict}  |  Added theorems: {d.addedTheorems.size}  |  Removed: {d.removedTheorems.size}"
  IO.println s!"Base SHA-256: {takeStr d.baseSha256 16}...  |  Head SHA-256: {takeStr d.headSha256 16}..."
  if !d.regressions.isEmpty then
    IO.println s!"\n[REGRESSIONS: {d.regressions.size}]"
    for item in d.regressions do
      IO.println s!"  ! {item.tag}  {item.detail}"
  if !d.warnings.isEmpty then
    IO.println s!"\n[WARNINGS: {d.warnings.size}]"
    for item in d.warnings do
      IO.println s!"  ~ {item.tag}  {item.detail}"
  if !d.improvements.isEmpty then
    IO.println s!"\n[IMPROVEMENTS: {d.improvements.size}]"
    for item in d.improvements do
      IO.println s!"  + {item.tag}  {item.detail}"
  if d.regressions.isEmpty && d.warnings.isEmpty then
    IO.println "\nClean transition: zero regressions and zero statement tampering detected."

def buildDiffMarkdown (d : DiffReport) : String := Id.run do
  let mut lines : Array String := #[
    s!"# lean-cut Diff: {d.baseLabel} -> {d.headLabel}",
    "",
    s!"- **Verdict:** `{d.verdict}`",
    s!"- **Theorems:** +{d.addedTheorems.size} added, -{d.removedTheorems.size} removed",
    s!"- **Base SHA-256:** `{takeStr d.baseSha256 16}...` -> **Head SHA-256:** `{takeStr d.headSha256 16}...`",
    ""
  ]
  if !d.regressions.isEmpty then
    lines := lines.push "## Regressions"
    for item in d.regressions do lines := lines.push s!"- `{item.tag}`: `{item.detail}`"
    lines := lines.push ""
  if !d.warnings.isEmpty then
    lines := lines.push "## Warnings"
    for item in d.warnings do lines := lines.push s!"- `{item.tag}`: `{item.detail}`"
    lines := lines.push ""
  if !d.improvements.isEmpty then
    lines := lines.push "## Improvements"
    for item in d.improvements do lines := lines.push s!"- `{item.tag}`: `{item.detail}`"
    lines := lines.push ""
  return String.intercalate "\n" lines.toList

end LeanCut.Report
