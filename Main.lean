import Lean
import LeanCut

open Lean LeanCut

private def usageText : String :=
"lean-cut " ++ LeanCut.version ++ " (pure Lean 4 kernel-term auditor, seam checker, diff gate, and typeclass weakener)

Usage:
  lean-cut audit  [OPTIONS] [MODULES...]   Audit compiled .olean kernel terms + Price Ledger
  lean-cut seam   [OPTIONS] [MODULES...]   Audit + execution-to-proof Seam Cut (VC111 T[d := f] + lean-cut.toml)
  lean-cut diff   [OPTIONS] <base> <head>  Compare two Cut Certificate JSON files (PR regression gate)
  lean-cut weaken [OPTIONS] [MODULES...]   Iteratively remove unused Prop typeclasses until fixpoint

Common options (audit / seam):
  --project DIR          Target Lean 4 project directory (resolves LEAN_PATH via `lake env`)
  --manifest FILE        Path to lean-cut.toml seam manifest (auto-detected in --project for `seam`)
  --entry DEF            Execution entrypoint def (repeatable; auto-detects `main` if omitted)
  --claim THM            Declared claim theorem (repeatable)
  --refusal SPEC         SW4 refusal counterexample `TargetDef := BadStubDef` (repeatable)
  --allow-premise DEF    Declare an unverified seam premise (repeatable)
  --allow-escape DEF     Explicitly acknowledge a reachable trust escape (repeatable)
  --strict-boundary      Treat uncovered exec defs, disconnected specs, and parametric specs as FAIL
  --strict               Exit with code 1 if verdict is FAIL
  --label NAME           Display label for report and certificate
  --cert FILE            Write Cut Certificate JSON to FILE
  --markdown FILE        Write GitHub Markdown summary to FILE
  --lean-path PATH       Explicit LEAN_PATH override
  --no-lake              Do not invoke `lake env` (load .oleans directly from --project / LEAN_PATH)
  --no-semantic          Skip MetaM semantic probes (vacuity, tautology, VC111 redundancy & T[d := f])
  --include-aux          Include compiler-generated auxiliary lemmas
  --allow-bv-decide      Treat bv_decide native axioms as WARN instead of FAIL
  --allow-native-decide  Treat native_decide axioms as WARN instead of FAIL

Diff options:
  --strict               Exit with code 1 on regressions
  --allow-type-change    Downgrade statement/spec-def changes from FAIL to WARN
  --allow-removed        Downgrade removed theorems from FAIL to WARN
  --allow-bv-decide      Do not fail on new bv_decide uses
  --allow-native-decide  Do not fail on new native_decide uses
  --markdown FILE        Write diff Markdown report to FILE
  --json FILE            Write diff JSON report to FILE

Weaken options:
  --project DIR          Target Lean 4 project directory (default: .)
  --apply                Apply removals in waves, rebuilding after each wave with rollback on failure
  --dry-run              Preview wave-1 and transitive cascade candidates without editing files (default)
  --max-waves N          Maximum fixpoint waves (default: 10)
  --no-lake              Rebuild with `lean -o` instead of `lake build`
  --lean-path PATH       Explicit LEAN_PATH override"

private structure CliArgs where
  project : Option System.FilePath := none
  manifest : Option System.FilePath := none
  label : Option String := none
  cert : Option System.FilePath := none
  markdown : Option System.FilePath := none
  jsonOut : Option System.FilePath := none
  leanPath : Option String := none
  entries : Array String := #[]
  claims : Array String := #[]
  refusals : Array String := #[]
  allowedPremises : Array String := #[]
  allowedEscapes : Array String := #[]
  allowedAxioms : Array String := #[]
  strict : Bool := false
  strictBoundary : Bool := false
  noLake : Bool := false
  noSemantic : Bool := false
  includeAux : Bool := false
  allowBvDecide : Bool := false
  allowNativeDecide : Bool := false
  allowTypeChange : Bool := false
  allowRemoved : Bool := false
  apply : Bool := false
  maxWaves : Nat := 10
  positionals : Array String := #[]

private def parseFlags (args : List String) : Except String CliArgs := do
  let rec loop (xs : List String) (acc : CliArgs) : Except String CliArgs :=
    match xs with
    | [] => pure acc
    | "--project" :: v :: rest => loop rest { acc with project := some v }
    | "--manifest" :: v :: rest => loop rest { acc with manifest := some v }
    | "--label" :: v :: rest => loop rest { acc with label := some v }
    | "--cert" :: v :: rest => loop rest { acc with cert := some v }
    | "--markdown" :: v :: rest => loop rest { acc with markdown := some v }
    | "--json" :: v :: rest => loop rest { acc with jsonOut := some v }
    | "--lean-path" :: v :: rest => loop rest { acc with leanPath := some v }
    | "--entry" :: v :: rest => loop rest { acc with entries := acc.entries.push v }
    | "--claim" :: v :: rest => loop rest { acc with claims := acc.claims.push v }
    | "--refusal" :: v :: rest => loop rest { acc with refusals := acc.refusals.push v }
    | "--allow-premise" :: v :: rest => loop rest { acc with allowedPremises := acc.allowedPremises.push v }
    | "--allow-escape" :: v :: rest => loop rest { acc with allowedEscapes := acc.allowedEscapes.push v }
    | "--allow-axiom" :: v :: rest => loop rest { acc with allowedAxioms := acc.allowedAxioms.push v }
    | "--max-waves" :: v :: rest =>
      match v.toNat? with
      | some n => loop rest { acc with maxWaves := n }
      | none => throw s!"invalid --max-waves value: {v}"
    | "--strict" :: rest => loop rest { acc with strict := true }
    | "--strict-boundary" :: rest => loop rest { acc with strictBoundary := true }
    | "--no-lake" :: rest => loop rest { acc with noLake := true }
    | "--no-semantic" :: rest => loop rest { acc with noSemantic := true }
    | "--include-aux" :: rest => loop rest { acc with includeAux := true }
    | "--allow-bv-decide" :: rest => loop rest { acc with allowBvDecide := true }
    | "--allow-native-decide" :: rest => loop rest { acc with allowNativeDecide := true }
    | "--allow-type-change" :: rest => loop rest { acc with allowTypeChange := true }
    | "--allow-removed" :: rest => loop rest { acc with allowRemoved := true }
    | "--apply" :: rest => loop rest { acc with apply := true }
    | "--dry-run" :: rest => loop rest { acc with apply := false }
    | flag :: rest =>
      if flag.startsWith "-" then throw s!"unknown option: {flag}"
      else loop rest { acc with positionals := acc.positionals.push flag }
  loop args {}

private unsafe def cmdAuditOrSeam (isSeam : Bool) (rawArgs : List String) : IO UInt32 := do
  let cli ← match parseFlags rawArgs with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"Error: {e}"
      return 2

  -- Load lean-cut.toml if passed via --manifest, or auto-detect in --project for `seam`
  let manifestOpt : Option SeamManifest ← do
    match cli.manifest with
    | some p => some <$> Manifest.loadFile p
    | none =>
      if isSeam then
        let baseDir := cli.project.getD "."
        let autoPath := baseDir / "lean-cut.toml"
        if ← autoPath.pathExists then some <$> Manifest.loadFile autoPath
        else pure none
      else pure none

  let m := manifestOpt.getD {}
  let modules := if !cli.positionals.isEmpty then cli.positionals else m.modules
  if modules.isEmpty then
    IO.eprintln "Error: no Lean modules specified (pass module names or define `modules = [...]` in lean-cut.toml)."
    return 2

  let label := cli.label.getD (m.label.getD (String.intercalate ", " modules.toList))
  let entries := if !cli.entries.isEmpty then cli.entries else m.entries
  let claims := m.claims ++ cli.claims
  let refusals := m.refusals ++ cli.refusals
  let allowedPremises := m.allowedPremises ++ cli.allowedPremises
  let allowedEscapes := m.allowedEscapes ++ cli.allowedEscapes
  let allowedAxioms := m.allowedAxioms ++ cli.allowedAxioms
  let allowBv := cli.allowBvDecide || m.allowBvDecide
  let allowNative := cli.allowNativeDecide || m.allowNativeDecide
  let strictBoundary := cli.strictBoundary || m.strictBoundary

  Kernel.initTargetSearchPath cli.project cli.leanPath cli.noLake
  let extracted ← Kernel.extractModules modules (runSemantic := !cli.noSemantic) (includeAux := cli.includeAux)
  let mut res := Graph.analyze extracted {
    label := label
    includeAux := cli.includeAux
    runSemantic := !cli.noSemantic
    allowBvDecide := allowBv
    allowNativeDecide := allowNative
    allowedAxioms := allowedAxioms
  }

  let runSeam := isSeam || !entries.isEmpty || !claims.isEmpty || !refusals.isEmpty || manifestOpt.isSome
  if runSeam then
    let seamRep ← Seam.analyzeSeam extracted res entries claims refusals allowedPremises allowedEscapes
      (allowBvDecide := allowBv) (allowNativeDecide := allowNative)
      (strictBoundary := strictBoundary) (runParametricCheck := !cli.noSemantic)
    res := Graph.withComputedCertificateSha256 { res with seam := some seamRep }

  Report.printAuditReport res
  if let some s := res.seam then
    Report.printSeamReport s

  if let some certPath := cli.cert then
    IO.FS.writeFile certPath ((toJson res).pretty ++ "\n")
    IO.println s!"\nWrote Cut Certificate JSON: {certPath}"
  if let some mdPath := cli.markdown then
    IO.FS.writeFile mdPath (Report.buildAuditMarkdown res)
    IO.println s!"Wrote Markdown summary:     {mdPath}"

  let overallFail :=
    res.verdict == "FAIL" ||
    match res.seam with
    | some s => s.verdict == "FAIL"
    | none => false
  if cli.strict && overallFail then return 1
  return 0

private def cmdDiff (rawArgs : List String) : IO UInt32 := do
  let cli ← match parseFlags rawArgs with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"Error: {e}"
      return 2
  if cli.positionals.size != 2 then
    IO.eprintln "Usage: lean-cut diff [OPTIONS] <base.json> <head.json>"
    return 2
  let base ← Diff.loadCertificateFile cli.positionals[0]!
  let head ← Diff.loadCertificateFile cli.positionals[1]!
  let rep := Diff.compareCertificates base head
    (allowTypeChange := cli.allowTypeChange)
    (allowRemoved := cli.allowRemoved)
    (allowBvDecide := cli.allowBvDecide)
    (allowNativeDecide := cli.allowNativeDecide)
  Report.printDiffReport rep
  if let some mdPath := cli.markdown then
    IO.FS.writeFile mdPath (Report.buildDiffMarkdown rep)
    IO.println s!"\nWrote Markdown diff: {mdPath}"
  if let some jPath := cli.jsonOut then
    IO.FS.writeFile jPath ((toJson rep).pretty ++ "\n")
    IO.println s!"Wrote JSON diff:     {jPath}"
  if cli.strict && rep.verdict == "FAIL" then return 1
  return 0

private def cmdWeaken (rawArgs : List String) : IO UInt32 := do
  let cli ← match parseFlags rawArgs with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"Error: {e}"
      return 2
  if cli.positionals.isEmpty then
    IO.eprintln "Usage: lean-cut weaken [--project DIR] [--dry-run|--apply] <Module1> [Module2 ...]"
    return 2
  let proj := cli.project.getD "."
  Weaken.runWeaken proj cli.positionals (apply := cli.apply) (maxWaves := cli.maxWaves)
    (noLake := cli.noLake) (leanPath := cli.leanPath)

private unsafe def cmdInternalWeakenScan (rawArgs : List String) : IO UInt32 := do
  let cli ← match parseFlags rawArgs with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"Error: {e}"
      return 2
  let proj := cli.project.getD "."
  let scan ← Weaken.scanWaveIO proj cli.positionals cli.noLake cli.leanPath
  IO.println (toJson scan).compress
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
    IO.println usageText
    return 0
  | ["--version"] | ["-V"] =>
    IO.println s!"lean-cut {LeanCut.version}"
    return 0
  | "audit" :: rest | "run" :: rest =>
    cmdAuditOrSeam false rest
  | "seam" :: rest | "boundary" :: rest =>
    cmdAuditOrSeam true rest
  | "diff" :: rest =>
    cmdDiff rest
  | "weaken" :: rest =>
    cmdWeaken rest
  | "--internal-weaken-scan" :: rest =>
    cmdInternalWeakenScan rest
  | cmd :: _ =>
    IO.eprintln s!"Unknown command `{cmd}`.\n\n{usageText}"
    return 2
