import Lean
import LeanCut

open Lean LeanCut

private def check (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ASSERTION FAILED: {msg}"

private def runCmd (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd := cmd, args := args, cwd := cwd, env := env }

private def mkTempDir (prefixName : String) : IO System.FilePath := do
  let out ← runCmd "mktemp" #["-d", s!"/tmp/{prefixName}_XXXXXX"]
  if out.exitCode != 0 then
    throw <| IO.userError s!"mktemp failed: {out.stderr}"
  return System.FilePath.mk (trimStr out.stdout)

private def rmTree (p : System.FilePath) : IO Unit := do
  let _ ← runCmd "rm" #["-rf", p.toString]

private def compileLeanFile (dir : System.FilePath) (modName : String) : IO Unit := do
  let src := dir / s!"{modName}.lean"
  let olean := dir / s!"{modName}.olean"
  let out ← runCmd "lean" #["-o", olean.toString, src.toString] (cwd := some dir)
    (env := #[("LEAN_PATH", some dir.toString)])
  if out.exitCode != 0 then
    throw <| IO.userError s!"lean -o failed on {src}:\n{out.stdout}\n{out.stderr}"

private def locateLeanCutBin : IO System.FilePath := do
  let app ← IO.appPath
  match app.parent with
  | some dir =>
    let cand := dir / "lean-cut"
    if ← cand.pathExists then return cand
  | none => pure ()
  let fallback := System.FilePath.mk ".lake/build/bin/lean-cut"
  if ← fallback.pathExists then return fallback
  throw <| IO.userError "lean-cut binary not found (run `lake build` first)"

/-! ## 1. Pure Lean 4 SHA-256 NIST Vectors -/
private def testSha256 : IO Unit := do
  check (Hash.sha256 "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    s!"sha256('') mismatch: {Hash.sha256 ""}"
  check (Hash.sha256 "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    s!"sha256('abc') mismatch: {Hash.sha256 "abc"}"
  check (Hash.sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
          "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
    "sha256 NIST 2-block vector mismatch"
  IO.println "[PASS] testSha256"

/-! ## 2. Manifest (`lean-cut.toml`) Parser -/
private def testManifestParser : IO Unit := do
  let sample := "
# Seam manifest for test project
label = \"DemoSeam\"
[seam]
modules = [\"Demo.Main\"]
entries = [
  \"Demo.main\",
  \"Demo.api\"
]
claims = [\"Demo.soundness\"]
allowed_premises = [\"Demo.parseInput\"]
[policy]
strict_boundary = true
allow_bv_decide = true
"
  match Manifest.parseToml sample with
  | .error e => throw <| IO.userError s!"parseToml failed: {e}"
  | .ok m =>
    check (m.label == some "DemoSeam") "manifest label"
    check (m.modules == #["Demo.Main"]) "manifest modules"
    check (m.entries == #["Demo.main", "Demo.api"]) "manifest entries"
    check (m.claims == #["Demo.soundness"]) "manifest claims"
    check (m.allowedPremises == #["Demo.parseInput"]) "manifest allowedPremises"
    check m.strictBoundary "manifest strictBoundary"
    check m.allowBvDecide "manifest allowBvDecide"
    check (!m.allowNativeDecide) "manifest allowNativeDecide default false"
  match Manifest.parseToml "bogus_key = true\n" with
  | .ok _ => throw <| IO.userError "expected parseToml to reject unknown key"
  | .error _ => pure ()
  IO.println "[PASS] testManifestParser"

/-! ## 3. Full Controls Suite (`tests/controls.lean`) + Price Ledger -/
private def testControls (bin : System.FilePath) : IO Unit := do
  let tmp ← mkTempDir "leancut_ctrl"
  try
    let src ← IO.FS.readFile "tests/controls.lean"
    IO.FS.writeFile (tmp / "controls.lean") src
    compileLeanFile tmp "controls"
    let certPath := tmp / "cert.json"
    let mdPath := tmp / "report.md"
    let out ← runCmd bin.toString #[
      "audit", "--no-lake", "--strict", "--project", tmp.toString,
      "--label", "Controls", "--cert", certPath.toString, "--markdown", mdPath.toString,
      "controls"
    ]
    check (out.exitCode == 1) s!"controls strict audit should exit 1, got {out.exitCode}\n{out.stderr}"
    let cert ← Diff.loadCertificateFile certPath
    check (cert.verdict == "FAIL") "controls verdict FAIL"
    check (cert.sorryHits.contains "Controls.cheat_hidden_sorry") "sorry caught"
    check (cert.customAxiomHits.any fun h => h.theoremName == "Controls.cheat_custom_axiom") "custom axiom caught"
    check (cert.nativeDecideHits.contains "Controls.cheat_native_decide") "native_decide caught"
    check (cert.trustLeakHits.any fun h => h.theoremName == "Controls.cheat_implemented_by_spec") "implemented_by caught"
    check (!cert.trustLeakHits.any fun h => h.theoremName == "Controls.clean_inductive_ctorIdx")
      "compiler ctorIdx must NOT be flagged as trust leak"
    for name in #["Controls.cheat_collapsed_true_spec", "Controls.cheat_vacuous_false_spec", "Controls.cheat_constant_fn_spec"] do
      check (cert.degenSpecHits.any fun h => h.theoremName == name) s!"degen spec caught: {name}"
    for name in #["Controls.cheat_semantic_vacuous_def", "Controls.cheat_semantic_vacuous_pair", "Controls.cheat_vacuous_with_extra"] do
      check (cert.semanticVacuousHits.any fun h => h.theoremName == name) s!"vacuous caught: {name}"
    match cert.semanticVacuousHits.find? fun h => h.theoremName == "Controls.cheat_vacuous_with_extra" with
    | some h =>
      check (h.core.contains "h_gt" && h.core.contains "h_lt" && !h.core.contains "h_even")
        s!"MUS vacuous core should be [h_gt, h_lt], got {h.core.toList}"
    | none => throw <| IO.userError "missing cheat_vacuous_with_extra"
    check (!cert.semanticVacuousHits.any fun h => h.theoremName == "Controls.clean_genuine_negation")
      "clean_genuine_negation must NOT be vacuous"
    check (cert.semanticTautologyHits.contains "Controls.cheat_semantic_tautology") "tautology caught"

    -- VC111 overlap & joint redundancy checks
    match cert.semanticRedundantHits.find? fun h => h.theoremName == "Controls.cheat_semantic_redundant_premise" with
    | some h =>
      check (h.jointlyDroppable == #["h_fake"] && h.minimalCore == #["h_real"] && !h.vc111Overlap)
        s!"redundant_premise core mismatch: {toJson h}"
    | none => throw <| IO.userError "missing cheat_semantic_redundant_premise"
    match cert.semanticRedundantHits.find? fun h => h.theoremName == "Controls.cheat_leave_one_out_pair" with
    | some h =>
      check (h.vc111Overlap && h.jointlyDroppable.size == 1 && h.minimalCore.size == 1)
        s!"VC111 overlap mismatch: {toJson h}"
    | none => throw <| IO.userError "missing cheat_leave_one_out_pair"
    match cert.semanticRedundantHits.find? fun h => h.theoremName == "Controls.cheat_jointly_droppable_pair" with
    | some h =>
      check (!h.vc111Overlap && h.jointlyDroppable.size == 2 && h.minimalCore == #["h_real"])
        s!"jointly_droppable_pair mismatch: {toJson h}"
    | none => throw <| IO.userError "missing cheat_jointly_droppable_pair"

    check (cert.selfIdentityHits.contains "Controls.cheat_self_identity") "self-identity caught"
    for name in #["Controls.cheat_underscore_unused", "Controls.cheat_dead_have",
                  "Controls.cheat_transitive_dead_have", "Controls.cheat_vacuous_bypass",
                  "Controls.cheat_trivial_rfl"] do
      check (cert.unusedExplicitProp.any fun h => h.theoremName == name) s!"unused explicit Prop: {name}"
    check (cert.transitiveUnusedExplicitProp.any fun h => h.theoremName == "Controls.cheat_transitive_unused_prop")
      "transitive unused explicit Prop caught"
    check (cert.unusedInstanceProp.any fun h => h.theoremName == "Controls.instGuardedByMarker")
      "VC12 instance guard separated"
    check (!cert.unusedImplicitProp.any fun h => h.theoremName == "Controls.instGuardedByMarker")
      "VC12 instance guard NOT in theorem unusedImplicitProp"
    for name in #["Controls.cheat_unused_struct_field",
                  "Controls.cheat_transitive_struct_field", "Controls.cheat_struct_through_def"] do
      check (cert.structFieldHits.any fun h => h.theoremName == name) s!"struct field hit: {name}"
    check (cert.structFieldHits.any fun h => h.theoremName == "Controls.cheat_transitive_struct_field" && h.transitive)
      "transitive struct flag true"
    check (cert.structFieldHits.any fun h => h.theoremName == "Controls.cheat_struct_through_def" && h.transitive)
      "def-forwarded struct flag true"

    -- Price Ledger ("What stands if you drop X")
    check (cert.priceLedger.any fun r => r.dependency == "sorryAx" && r.fallsCount >= 1) "price ledger has sorryAx"
    check (cert.priceLedger.any fun r => r.dependency == "Controls.secret_oracle" && r.fallsCount >= 1) "price ledger has custom axiom"
    check (cert.priceLedger.any fun r => r.category == "runtime_escape" && r.fallsCount >= 1) "price ledger has runtime escape"

    -- Clean controls: ZERO alarms on any `Controls.clean_*`
    let cleanNames := #[
      "Controls.clean_uses_both", "Controls.clean_add_zero",
      "Controls.clean_uses_all_struct_fields", "Controls.clean_genuine_negation",
      "Controls.clean_arithmetic_implication", "Controls.clean_inductive_ctorIdx",
      "Controls.clean_transitive_struct_uses_all"
    ]
    for cn in cleanNames do
      check (!cert.sorryHits.contains cn) s!"clean {cn} in sorry"
      check (!cert.trustLeakHits.any fun h => h.theoremName == cn) s!"clean {cn} in trustLeak"
      check (!cert.semanticVacuousHits.any fun h => h.theoremName == cn) s!"clean {cn} in vacuous"
      check (!cert.semanticTautologyHits.contains cn) s!"clean {cn} in tautology"
      check (!cert.unusedExplicitProp.any fun h => h.theoremName == cn) s!"clean {cn} in unusedExplicit"
      check (!cert.structFieldHits.any fun h => h.theoremName == cn) s!"clean {cn} in structField"
    IO.println "[PASS] testControls"
  finally
    rmTree tmp

/-! ## 4. Seam Cut + VC111 `T[d := f]` Def-Replacement + `lean-cut.toml` -/
private def testSeamAndVC111 (bin : System.FilePath) : IO Unit := do
  let tmp ← mkTempDir "leancut_seam"
  try
    -- Case A: Adversarial seam with parametric specs, trust escape, disconnected spec, uncovered premise, struct projections
    let advSrc := "
namespace SeamDemo

structure Cfg where
  limit : Nat
  enabled : Bool

def parseInput (x : Nat) : Nat := x + 2
def evalFast (x : Nat) : Nat := x + 1
def transformList (xs : List Nat) : List Nat := xs.reverse
def verifiedStep (x : Nat) : Nat := x + 1
def weakBoundFn (x : Nat) : Nat := x + 1
def condStep (x : Nat) : Nat := x + 1
def zeroStub (_x : Nat) : Nat := 0
def boolStub (_b : Bool) : Bool := false
def recStub : Nat → Nat
  | 0 => 1
  | n + 1 => recStub n

-- Eta-contracted Prop predicate: MUST be classified as Prop def, NOT exec def!
def isPos (x : Nat) : Prop := x > 0
def EtaValid : Nat → Prop := isPos

def backdoorImpl (x : Nat) : Nat := x + 999
@[implemented_by backdoorImpl]
def sketchyExec (x : Nat) : Nat := x

def runApp (cfg : Cfg) (x : Nat) : Nat :=
  if cfg.enabled then
    verifiedStep (evalFast (parseInput x)) + (transformList [x]).length + weakBoundFn x + condStep x + sketchyExec cfg.limit
  else 0

-- Toy def unreachable from runApp
def toyModel (x : Nat) : Nat := x * 2
theorem toy_spec (x : Nat) : toyModel x = x * 2 := rfl

-- Genuine non-parametric bridge covering verifiedStep
theorem verifiedStep_pos (x : Nat) : verifiedStep x > 0 := by
  simp [verifiedStep]

-- Conditional bridge covering condStep (SW3a: requires caller premise `x > 5`)
theorem condStep_gt5 (x : Nat) (h : x > 5) : condStep x > 5 := by
  simp [condStep]; omega

-- Eta-contracted conditional proof: MUST still expose `x > 5` as conditional actingPremise!
theorem condStep_gt5_eta (x : Nat) : x > 5 → condStep x > 5 :=
  condStep_gt5 x

-- Genuine `Ne` negation goal: MUST NOT be falsely flagged as SEMANTIC-VACUOUS!
theorem clean_ne_goal (n : Nat) (h1 : n > 10) (h2 : n < 5) : n ≠ 999 := by
  omega

-- Weak spec that is NOT fully parametric, yet fails to exclude `zeroStub` (SW4 refusal bypass!)
theorem weak_bound_ok (x : Nat) : weakBoundFn x ≤ x + 100 := by
  simp [weakBoundFn]

-- Sloppy claim with unused explicit Prop premise (SW3a / U4 MUST reject as FAILED-PREMISES!)
theorem sloppy_claim (x : Nat) (_h_extra : x > 100) : verifiedStep x > 0 := by
  simp [verifiedStep]

-- VC111 parametric specs that MUST NOT credit evalFast or transformList!
theorem fake_nonneg (x : Nat) : evalFast x ≥ 0 := Nat.zero_le _
theorem fake_list_len (xs : List Nat) : (transformList xs).length ≥ 0 := Nat.zero_le _
theorem fake_det (x y : Nat) (h : x = y) : evalFast x = evalFast y := congrArg evalFast h
theorem fake_imp (x : Nat) (h : evalFast x = 42) : evalFast x = 42 := h
-- Conjunctive piggybacking: evalFast is dead here (`T -> ∀ f, T[evalFast := f]`), while verifiedStep is real!
theorem fake_conjunctive (x : Nat) : evalFast x = evalFast x ∧ verifiedStep x > 0 :=
  ⟨rfl, verifiedStep_pos x⟩

end SeamDemo
"
    IO.FS.writeFile (tmp / "SeamDemo.lean") advSrc
    compileLeanFile tmp "SeamDemo"

    let certPath := tmp / "seam_adv.json"
    let out ← runCmd bin.toString #[
      "seam", "--no-lake", "--strict", "--project", tmp.toString,
      "--entry", "SeamDemo.runApp",
      "--claim", "SeamDemo.verifiedStep_pos",
      "--claim", "SeamDemo.condStep_gt5",
      "--claim", "SeamDemo.condStep_gt5_eta",
      "--claim", "SeamDemo.fake_nonneg",
      "--claim", "SeamDemo.toy_spec",
      "--claim", "SeamDemo.sloppy_claim",
      "--refusal", "SeamDemo.weakBoundFn := SeamDemo.zeroStub",
      "--refusal", "SeamDemo.verifiedStep := SeamDemo.zeroStub",
      "--refusal", "SeamDemo.verifiedStep := SeamDemo.recStub",
      "--refusal", "SeamDemo.verifiedStep := SeamDemo.boolStub",
      "--cert", certPath.toString,
      "SeamDemo"
    ]
    check (out.exitCode == 1) s!"adversarial seam should fail under --strict, got {out.exitCode}"
    let cert ← Diff.loadCertificateFile certPath
    let some s := cert.seam | throw <| IO.userError "missing seam report"
    check (s.verdict == "FAIL") "adversarial seam verdict FAIL"
    check (s.trustEscapes.any fun e => e.defName == "SeamDemo.sketchyExec") "sketchyExec caught as EXEC-TRUST-ESCAPE"
    check (s.verifiedDefs.any fun v => v.defName == "SeamDemo.verifiedStep") "verifiedStep is VERIFIED-BRIDGE"
    -- Crucial VC111 check: evalFast & transformList MUST NOT be verified (even via conjunctive piggybacking)!
    check (!s.verifiedDefs.any fun v => v.defName == "SeamDemo.evalFast")
      "VC111: evalFast must NOT be credited by parametric or conjunctive-piggyback theorems!"
    check (!s.verifiedDefs.any fun v => v.defName == "SeamDemo.transformList")
      "VC111: transformList must NOT be credited by parametric length >= 0!"
    check (s.uncoveredDefs.any fun u => u.defName == "SeamDemo.evalFast") "evalFast stays UNCOVERED-EXEC"
    check (s.uncoveredDefs.any fun u => u.defName == "SeamDemo.transformList") "transformList stays UNCOVERED-EXEC"
    check (s.uncoveredDefs.any fun u => u.defName == "SeamDemo.parseInput") "parseInput is UNCOVERED-EXEC"
    -- Struct projections Cfg.limit / Cfg.enabled must be skipped from UNCOVERED-EXEC
    check (!s.uncoveredDefs.any fun u => u.defName == "SeamDemo.Cfg.limit" || u.defName == "SeamDemo.Cfg.enabled")
      "struct projection getters must be skipped"
    check (s.skippedProjFns >= 2) s!"expected >= 2 skipped proj fns, got {s.skippedProjFns}"
    -- Parametric specs list must contain all 5 fake theorems (including conjunctive piggybacking!)
    for pt in #["SeamDemo.fake_nonneg", "SeamDemo.fake_list_len", "SeamDemo.fake_det",
                "SeamDemo.fake_imp", "SeamDemo.fake_conjunctive"] do
      check (s.parametricSpecs.any fun p => p.theoremName == pt) s!"missing PARAMETRIC-SPEC: {pt}"
    -- Disconnected spec caught
    check (s.disconnectedSpecs.any fun d => d.theoremName == "SeamDemo.toy_spec") "toy_spec is DISCONNECTED-SPEC"
    -- Claims check: verifiedStep_pos STANDS (unconditional), condStep_gt5 STANDS (conditional!), fake_nonneg PARAMETRIC, toy_spec DISCONNECTED, sloppy_claim FAILED-PREMISES
    check (s.claimStatuses.any fun c => c.claim == "SeamDemo.verifiedStep_pos" && c.status == "STANDS" && c.unconditional)
      "verifiedStep_pos claim STANDS unconditional"
    check (s.claimStatuses.any fun c => c.claim == "SeamDemo.condStep_gt5" && c.status == "STANDS" && !c.unconditional && !c.actingPremises.isEmpty)
      "condStep_gt5 claim STANDS conditional with explicit actingPremises"
    check (s.claimStatuses.any fun c => c.claim == "SeamDemo.condStep_gt5_eta" && c.status == "STANDS" && !c.unconditional && !c.actingPremises.isEmpty)
      "eta-contracted condStep_gt5_eta MUST still be marked conditional with actingPremises"
    check (!cert.semanticVacuousHits.any fun h => h.theoremName == "SeamDemo.clean_ne_goal")
      "Ne negation goal must NOT be falsely flagged as SEMANTIC-VACUOUS"
    check (!s.uncoveredDefs.any fun u => u.defName == "SeamDemo.EtaValid")
      "eta-contracted Prop def EtaValid must NOT be misclassified as UNCOVERED-EXEC"
    check (s.verifiedDefs.any fun v => v.defName == "SeamDemo.condStep" && v.unconditionalCount == 0 && !v.actingPremises.isEmpty)
      "condStep bridge must expose SW3a actingPremises"
    check (s.claimStatuses.any fun c => c.claim == "SeamDemo.fake_nonneg" && c.status == "PARAMETRIC") "fake_nonneg claim PARAMETRIC"
    check (s.claimStatuses.any fun c => c.claim == "SeamDemo.toy_spec" && c.status == "DISCONNECTED") "toy_spec claim DISCONNECTED"
    check (s.claimStatuses.any fun c => c.claim == "SeamDemo.sloppy_claim" && c.status == "FAILED-PREMISES") "sloppy_claim FAILED-PREMISES"
    -- SW0/SW4 Refusals check: BYPASSED, REFUTED, INCONCLUSIVE, and INVALID (type mismatch!)
    check (s.refusalStatuses.any fun r => r.targetDef == "SeamDemo.weakBoundFn" && r.status == "BYPASSED")
      "SW4 refusal weakBoundFn := zeroStub must be BYPASSED"
    check (s.refusalStatuses.any fun r => r.targetDef == "SeamDemo.verifiedStep" && r.badDef == "SeamDemo.zeroStub" && r.status == "REFUTED")
      "SW4 refusal verifiedStep := zeroStub must be Meta.check-REFUTED"
    check (s.refusalStatuses.any fun r => r.targetDef == "SeamDemo.verifiedStep" && r.badDef == "SeamDemo.recStub" && r.status == "INCONCLUSIVE")
      "SW0: recursive stub refusal must be INCONCLUSIVE, never falsely REFUTED"
    check (s.refusalStatuses.any fun r => r.targetDef == "SeamDemo.verifiedStep" && r.badDef == "SeamDemo.boolStub" && r.status == "INVALID")
      "type-mismatched refusal must be INVALID, not silently INCONCLUSIVE"

    -- Case B: Clean project with `lean-cut.toml` declaring allowed_premises + SW4 refusal -> PASS even under --strict-boundary!
    let cleanDir := tmp / "clean_proj"
    IO.FS.createDirAll cleanDir
    let cleanSrc := "
namespace CleanApp

def parseRaw (x : Nat) : Nat := x + 2
def coreStep (x : Nat) : Nat := x + 1
def zeroStub (_x : Nat) : Nat := 0
def main (x : Nat) : Nat := coreStep (parseRaw x)

theorem coreStep_pos (x : Nat) : coreStep x > x := by
  simp [coreStep]

theorem main_pos (x : Nat) : main x > x := by
  simp [main, coreStep, parseRaw]
  omega

end CleanApp
"
    let cleanToml := "
label = \"CleanApp\"
modules = [\"CleanApp\"]
entries = [\"CleanApp.main\"]
claims = [\"CleanApp.main_pos\", \"CleanApp.coreStep_pos\"]
refusals = [\"CleanApp.coreStep := CleanApp.zeroStub\"]
allowed_premises = [\"CleanApp.parseRaw\"]
strict_boundary = true
"
    IO.FS.writeFile (cleanDir / "CleanApp.lean") cleanSrc
    IO.FS.writeFile (cleanDir / "lean-cut.toml") cleanToml
    compileLeanFile cleanDir "CleanApp"

    let cleanCertPath := cleanDir / "clean_cert.json"
    let out2 ← runCmd bin.toString #[
      "seam", "--no-lake", "--strict", "--project", cleanDir.toString,
      "--cert", cleanCertPath.toString
    ]
    check (out2.exitCode == 0) s!"clean seam with manifest should PASS, got {out2.exitCode}\n{out2.stdout}\n{out2.stderr}"
    let cleanCert ← Diff.loadCertificateFile cleanCertPath
    let some cs := cleanCert.seam | throw <| IO.userError "missing clean seam"
    check (cs.verdict == "PASS") s!"expected clean seam PASS, got {cs.verdict}: {cs.failReasons.toList}"
    check (cs.declaredPremises.any fun p => p.defName == "CleanApp.parseRaw") "parseRaw is DECLARED-PREMISE"
    check (cs.uncoveredDefs.isEmpty) "0 uncovered defs in clean seam"
    check (cs.claimStatuses.all fun c => c.status == "STANDS") "all claims STAND"
    check (cs.refusalStatuses.all fun r => r.status == "REFUTED") "all SW4 refusals kernel-REFUTED"
    IO.println "[PASS] testSeamAndVC111"
  finally
    rmTree tmp

/-! ## 5. Cut Certificate Diff Engine (`lean-cut diff`) -/
private def testDiff (bin : System.FilePath) : IO Unit := do
  let tmp ← mkTempDir "leancut_diff"
  try
    let baseSrc := "
namespace DiffDemo
universe u
def InnerLimit (n : Nat) : Prop := n > 10
def ValidOut (n : Nat) : Prop := InnerLimit n
def OpaqueTarget (n : Nat) : Nat := n + 1
theorem poly_id (α : Type u) (x : α) : x = x := rfl
theorem add_zero (n : Nat) : n + 0 = n := rfl
theorem valid_step (n : Nat) (h : n > 10) : ValidOut (n + 1) := by
  unfold ValidOut InnerLimit; omega
theorem opaque_spec (n : Nat) : OpaqueTarget n = OpaqueTarget n := rfl
theorem keep_me (n : Nat) : n = n := rfl
end DiffDemo
"
    -- Alpha-renamed & universe-renamed identical file (`u -> v`): MUST PASS diff with 0 regressions!
    let alphaSrc := "
namespace DiffDemo
universe v
def InnerLimit (k : Nat) : Prop := k > 10
def ValidOut (k : Nat) : Prop := InnerLimit k
def OpaqueTarget (k : Nat) : Nat := k + 1
theorem poly_id (β : Type v) (y : β) : y = y := rfl
theorem add_zero (m : Nat) : m + 0 = m := rfl
theorem valid_step (k : Nat) (hk : k > 10) : ValidOut (k + 1) := by
  unfold ValidOut InnerLimit; omega
theorem opaque_spec (m : Nat) : OpaqueTarget m = OpaqueTarget m := rfl
theorem keep_me (z : Nat) : z = z := rfl
end DiffDemo
"
    -- Tampered file: changed statement + 2-hop weakened InnerLimit + def->opaque + removed theorem + new sorry!
    let tamperedSrc := "
namespace DiffDemo
universe u
def InnerLimit (n : Nat) : Prop := n > 0
def ValidOut (n : Nat) : Prop := InnerLimit n
opaque OpaqueTarget (n : Nat) : Nat := n + 1
theorem poly_id (α : Type u) (x : α) : x = x := rfl
theorem add_zero (n : Nat) : n + 1 = n + 1 := rfl
theorem valid_step (n : Nat) (h : n > 10) : ValidOut (n + 1) := by
  unfold ValidOut InnerLimit; omega
theorem opaque_spec (n : Nat) : OpaqueTarget n = OpaqueTarget n := rfl
theorem sneaky_sorry (n : Nat) : n = n + 1 := by sorry
end DiffDemo
"
    let dBase := tmp / "base"
    let dAlpha := tmp / "alpha"
    let dTamper := tmp / "tamper"
    IO.FS.createDirAll dBase
    IO.FS.createDirAll dAlpha
    IO.FS.createDirAll dTamper

    IO.FS.writeFile (dBase / "DiffDemo.lean") baseSrc
    IO.FS.writeFile (dAlpha / "DiffDemo.lean") alphaSrc
    IO.FS.writeFile (dTamper / "DiffDemo.lean") tamperedSrc
    compileLeanFile dBase "DiffDemo"
    compileLeanFile dAlpha "DiffDemo"
    compileLeanFile dTamper "DiffDemo"

    let cBase := tmp / "base.json"
    let cAlpha := tmp / "alpha.json"
    let cTamper := tmp / "tamper.json"
    for (dir, certF) in #[(dBase, cBase), (dAlpha, cAlpha), (dTamper, cTamper)] do
      let r ← runCmd bin.toString #["audit", "--no-lake", "--project", dir.toString, "--cert", certF.toString, "DiffDemo"]
      check (r.exitCode == 0) s!"audit failed in diff setup: {r.stderr}"

    -- Base vs Alpha must PASS cleanly (alpha-invariant!)
    let dJson1 := tmp / "diff_alpha.json"
    let r1 ← runCmd bin.toString #["diff", "--strict", "--json", dJson1.toString, cBase.toString, cAlpha.toString]
    check (r1.exitCode == 0) s!"alpha-renamed diff should PASS, got {r1.exitCode}\n{r1.stdout}"

    -- Base vs Tampered must FAIL with STATEMENT-CHANGED, SPEC-DEF-CHANGED, THEOREM-REMOVED, NEW-SORRY
    let dJson2 := tmp / "diff_tamper.json"
    let r2 ← runCmd bin.toString #["diff", "--strict", "--json", dJson2.toString, cBase.toString, cTamper.toString]
    check (r2.exitCode == 1) s!"tampered diff should FAIL, got {r2.exitCode}"
    let rawJ ← IO.FS.readFile dJson2
    let rep : DiffReport ← match Json.parse rawJ >>= fromJson? with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"parse diff JSON failed: {e}"
    check (rep.regressions.any fun x => x.tag == "STATEMENT-CHANGED") "STATEMENT-CHANGED caught"
    check (rep.regressions.any fun x => x.tag == "SPEC-DEF-CHANGED" && hasSubstr x.detail "valid_step")
      "2-hop SPEC-DEF-CHANGED caught on valid_step"
    check (rep.regressions.any fun x => x.tag == "SPEC-DEF-CHANGED" && hasSubstr x.detail "opaque_spec")
      "def -> opaque SPEC-DEF-CHANGED caught on opaque_spec"
    check (rep.regressions.any fun x => x.tag == "THEOREM-REMOVED") "THEOREM-REMOVED caught"
    check (rep.regressions.any fun x => x.tag == "NEW-SORRY") "NEW-SORRY caught"
    IO.println "[PASS] testDiff"
  finally
    rmTree tmp

/-! ## 6. Native `weaken` (3-Wave Fixpoint + `findDeclarationRanges?` + `instance` Guard) -/
private def testWeaken (bin : System.FilePath) : IO Unit := do
  let tmp ← mkTempDir "leancut_weaken"
  try
    let src := "
namespace WeakenDemo

class TagClass (α : Type) : Prop where
  ok : True

class OutClass (α : Type) : Prop where
  done : True

-- Instance search guard MUST NOT be removed by weaken!
instance instGuarded {α : Type} [TagClass α] : OutClass α := ⟨trivial⟩

theorem step1 {α : Type} [instTag : TagClass α] (x : α) : x = x := rfl

theorem step2 {α : Type} [TagClass α] (x : α) : x = x :=
  step1 x

theorem step3 {α : Type} [TagClass α] (x : α) : x = x :=
  step2 x

end WeakenDemo
"
    let modFile := tmp / "WeakenDemo.lean"
    IO.FS.writeFile modFile src
    compileLeanFile tmp "WeakenDemo"

    -- Dry-run must preview 1 wave-1 (named [instTag : TagClass α]!) + 2 cascade candidates
    let rDry ← runCmd bin.toString #[
      "weaken", "--no-lake", "--dry-run", "--project", tmp.toString, "WeakenDemo"
    ]
    check (rDry.exitCode == 0) s!"weaken dry-run failed: {rDry.stderr}"
    check (hasSubstr rDry.stdout "Found 1 wave-1") s!"expected 1 wave-1 candidate:\n{rDry.stdout}"
    check (hasSubstr rDry.stdout "Plus 2 predicted transitive cascade") s!"expected 2 cascade candidates:\n{rDry.stdout}"
    check ((← IO.FS.readFile modFile) == src) "dry-run must not modify source"

    -- Apply must weaken all 3 theorems across 3 waves and keep `instGuarded` untouched
    let rApp ← runCmd bin.toString #[
      "weaken", "--no-lake", "--apply", "--project", tmp.toString, "WeakenDemo"
    ]
    check (rApp.exitCode == 0) s!"weaken apply failed: {rApp.stdout}\n{rApp.stderr}"
    check (hasSubstr rApp.stdout "3 theorem(s) weakened") s!"expected 3 theorems weakened:\n{rApp.stdout}"
    let after ← IO.FS.readFile modFile
    check (hasSubstr after "instance instGuarded {α : Type} [TagClass α]") "instance search guard must remain intact"
    check (!hasSubstr after "[instTag : TagClass α]") "named step1 weakened"
    check (!hasSubstr after "theorem step2 {α : Type} [TagClass α]") "step2 weakened"
    check (!hasSubstr after "theorem step3 {α : Type} [TagClass α]") "step3 weakened"
    IO.println "[PASS] testWeaken"
  finally
    rmTree tmp

/-! ## 7. In-Lean `#lean_cut_seam` Command (`SW3b` + `SW6`: Typed Seam Root Inside `lake build`) -/
private def testInLeanSeamElab : IO Unit := do
  let tmp ← mkTempDir "leancut_elab"
  try
    let libDir := System.FilePath.mk ".lake/build/lib/lean"
    let absLib ← IO.FS.realPath libDir
    let envPairs : Array (String × Option String) := #[("LEAN_PATH", some s!"{absLib}:{tmp}")]

    -- 7a. Clean typed `#lean_cut_seam` compiles with exit 0 and logs PASS + REFUTED
    let okSrc := "
import LeanCut.Elab

namespace ElabClean
def parseRaw (x : Nat) : Nat := x + 2
def coreStep (x : Nat) : Nat := x + 1
def zeroStub (_x : Nat) : Nat := 0
def main (x : Nat) : Nat := coreStep (parseRaw x)

theorem coreStep_pos (x : Nat) : coreStep x > x := by simp [coreStep]
theorem main_pos (x : Nat) : main x > x := by simp [main, coreStep, parseRaw]; omega

#lean_cut_seam
  entries  := [ElabClean.main]
  claims   := [ElabClean.main_pos, ElabClean.coreStep_pos]
  refusals := [ElabClean.coreStep := ElabClean.zeroStub]
  premises := [ElabClean.parseRaw]
  strict_boundary := true
end ElabClean
"
    let okFile := tmp / "ElabClean.lean"
    IO.FS.writeFile okFile okSrc
    let rOk ← runCmd "lean" #[okFile.toString] (env := envPairs)
    check (rOk.exitCode == 0) s!"#lean_cut_seam clean file should compile, got {rOk.exitCode}:\n{rOk.stdout}\n{rOk.stderr}"
    check (hasSubstr rOk.stdout "Audit: PASS | Seam: PASS") s!"expected PASS log:\n{rOk.stdout}"
    check (hasSubstr rOk.stdout "refusal [REFUTED]") s!"expected REFUTED refusal:\n{rOk.stdout}"

    -- 7b. Type-mismatched refusal MUST be rejected by Lean's own compiler at elaboration time!
    let badTypeSrc := "
import LeanCut.Elab

namespace ElabBadType
def coreStep (x : Nat) : Nat := x + 1
def boolStub (_b : Bool) : Bool := false
def main (x : Nat) : Nat := coreStep x
theorem main_pos (x : Nat) : main x > 0 := by simp [main, coreStep]

#lean_cut_seam
  entries  := [ElabBadType.main]
  claims   := [ElabBadType.main_pos]
  refusals := [ElabBadType.coreStep := ElabBadType.boolStub]
end ElabBadType
"
    let badTypeFile := tmp / "ElabBadType.lean"
    IO.FS.writeFile badTypeFile badTypeSrc
    let rBadT ← runCmd "lean" #[badTypeFile.toString] (env := envPairs)
    check (rBadT.exitCode != 0) "type-mismatched refusal must fail compilation"
    check (hasSubstr (rBadT.stdout ++ rBadT.stderr) "type mismatch")
      s!"expected type mismatch error:\n{rBadT.stdout}\n{rBadT.stderr}"

    -- 7c. Bypassed refusal inside `#lean_cut_seam` MUST fail compilation!
    let badRefSrc := "
import LeanCut.Elab

namespace ElabBadRef
def coreStep (x : Nat) : Nat := x + 1
def zeroStub (_x : Nat) : Nat := 0
def main (x : Nat) : Nat := coreStep x
theorem weak_ok (x : Nat) : coreStep x ≤ x + 10 := by simp [coreStep]

#lean_cut_seam
  entries  := [ElabBadRef.main]
  claims   := [ElabBadRef.weak_ok]
  refusals := [ElabBadRef.coreStep := ElabBadRef.zeroStub]
end ElabBadRef
"
    let badRefFile := tmp / "ElabBadRef.lean"
    IO.FS.writeFile badRefFile badRefSrc
    let rBadR ← runCmd "lean" #[badRefFile.toString] (env := envPairs)
    check (rBadR.exitCode != 0) "bypassed refusal inside #lean_cut_seam must fail compilation"
    check (hasSubstr (rBadR.stdout ++ rBadR.stderr) "refusal [BYPASSED]")
      s!"expected BYPASSED error:\n{rBadR.stdout}\n{rBadR.stderr}"

    IO.println "[PASS] testInLeanSeamElab"
  finally
    rmTree tmp

/-- Test v1.1 upgrades:
    - 256-bit (64-hex) DAG fingerprints & full-report certificateSha256 sensitivity to seam/defs
    - Diff manifest hardening: SEAM-SECTION-REMOVED, STRICT-BOUNDARY-WEAKENED, NEW-ALLOWED-ESCAPE,
      NEW-ALLOWED-PREMISE, REFUSAL-FAILED vs REFUSAL-BYPASSED
    - Implicit `{h : P}` vacuous premises, `{h : P}` and `Subtype` actingPremises,
      and eta-contracted proof redundancy detection -/
private def testV11Upgrades (bin : System.FilePath) : IO Unit := do
  let tmp ← mkTempDir "leancut_v11"
  try
    let src := "
namespace V11Demo
def coreStep (x : Nat) : Nat := x + 1
def zeroStub (_x : Nat) : Nat := 0
def helper (x : Nat) : Nat := x + 2
def main (x : Nat) : Nat := coreStep (helper x)

-- Implicit vacuous Prop premise `{h : n > 10 ∧ n < 5}` must be caught by SEMANTIC-VACUOUS!
theorem imp_vacuous (n : Nat) {h : n > 10 ∧ n < 5} : coreStep n = 999 := by
  omega

-- Eta-contracted proof with redundant explicit Prop hypotheses (`h1` implies `h2`):
private theorem eta_helper (n : Nat) (h1 : n > 10) (_h2 : n > 5) : n > 0 := by omega
theorem eta_redundant : ∀ (n : Nat), n > 10 → n > 5 → n > 0 := eta_helper

-- Implicit `{h : x > 0}` precondition must surface in actingPremises (conditional)!
theorem imp_cond (x : Nat) {h : x > 0} : coreStep x > 1 := by
  simp [coreStep]; omega

-- Subtype domain precondition `(x : {n : Nat // n > 0})` must surface in actingPremises!
theorem subtype_cond (x : {n : Nat // n > 0}) : helper x.val > 2 := by
  have hx := x.property
  simp [helper]; omega

-- Subtype hidden behind an `abbrev` alias must STILL be normalized and surfaced in actingPremises!
abbrev Positive := {n : Nat // n > 0}
theorem alias_subtype_cond (x : Positive) : helper x.val > 2 := by
  have hx := x.property
  simp [helper]; omega
end V11Demo
"
    let dProj := tmp / "proj"
    IO.FS.createDirAll dProj
    IO.FS.writeFile (dProj / "V11Demo.lean") src
    compileLeanFile dProj "V11Demo"

    -- 1. Audit without seam vs with seam: verify 64-hex fingerprints & full-report SHA-256 sensitivity
    let cAudit := tmp / "audit.json"
    let cSeamStrict := tmp / "seam_strict.json"
    let cSeamWeak := tmp / "seam_weak.json"

    let rA ← runCmd bin.toString #["audit", "--no-lake", "--project", dProj.toString, "--cert", cAudit.toString, "V11Demo"]
    check (rA.exitCode == 0) s!"v11 audit failed: {rA.stderr}"

    let rS1 ← runCmd bin.toString #[
      "seam", "--no-lake", "--project", dProj.toString,
      "--entry", "V11Demo.main",
      "--claim", "V11Demo.imp_cond",
      "--claim", "V11Demo.subtype_cond",
      "--claim", "V11Demo.alias_subtype_cond",
      "--refusal", "V11Demo.coreStep := V11Demo.zeroStub",
      "--strict-boundary",
      "--cert", cSeamStrict.toString, "V11Demo"
    ]
    check (rS1.exitCode == 0) s!"v11 strict seam failed: {rS1.stderr}"

    -- Weakened seam: strict_boundary dropped, new allowed premise & escape, missing refusal target!
    let rS2 ← runCmd bin.toString #[
      "seam", "--no-lake", "--project", dProj.toString,
      "--entry", "V11Demo.main",
      "--claim", "V11Demo.imp_cond",
      "--claim", "V11Demo.subtype_cond",
      "--refusal", "V11Demo.coreStep := V11Demo.zeroStub",
      "--refusal", "V11Demo.coreStep := V11Demo.noSuchStub",
      "--allow-premise", "V11Demo.helper",
      "--allow-escape", "V11Demo.helper",
      "--cert", cSeamWeak.toString, "V11Demo"
    ]
    check (rS2.exitCode == 0) s!"v11 weak seam failed: {rS2.stderr}"

    let parseCert (p : System.FilePath) : IO AuditResult := do
      let txt ← IO.FS.readFile p
      match Json.parse txt >>= fromJson? with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"parse cert {p} failed: {e}"

    let jA ← parseCert cAudit
    let jS1 ← parseCert cSeamStrict

    -- Verify 256-bit (64 hex chars) fingerprints everywhere
    check (jA.certificateSha256.length == 64) s!"expected 64-char cert sha, got {jA.certificateSha256.length}"
    check (jA.theoremFingerprints.all fun t => t.typeSha256.length == 64) "all theorem typeSha256 must be 64 hex chars"
    check (jA.defFingerprints.all fun d => d.bodySha256.length == 64) "all def bodySha256 must be 64 hex chars"
    -- Verify certificateSha256 covers the seam section!
    check (jA.certificateSha256 != jS1.certificateSha256) "certificateSha256 must change when seam section is attached"

    -- Verify implicit vacuous premise caught
    check (jA.semanticVacuousHits.any fun x => x.theoremName == "V11Demo.imp_vacuous")
      "implicit vacuous Prop hypothesis {h : n > 10 ∧ n < 5} must be caught"
    -- Verify eta-contracted proof redundancy caught
    check (jA.semanticRedundantHits.any fun x => x.theoremName == "V11Demo.eta_redundant")
      "eta-contracted proof redundancy must be caught directly from ti.type"

    -- Verify actingPremises surfaces both implicit `{h : x > 0}` and `Subtype`
    let some s1 := jS1.seam | throw <| IO.userError "missing seam section"
    let impClaim? := s1.claimStatuses.find? fun c => c.claim == "V11Demo.imp_cond"
    match impClaim? with
    | some c =>
      check (!c.unconditional) "imp_cond must be marked conditional"
      check (c.actingPremises.any fun p => hasSubstr p "{h:") s!"expected implicit h premise in {c.actingPremises}"
    | none => throw <| IO.userError "missing imp_cond claim status"

    let subClaim? := s1.claimStatuses.find? fun c => c.claim == "V11Demo.subtype_cond"
    match subClaim? with
    | some c =>
      check (!c.unconditional) "subtype_cond must be marked conditional"
      check (c.actingPremises.any fun p => hasSubstr p "Subtype") s!"expected Subtype in {c.actingPremises}"
    | none => throw <| IO.userError "missing subtype_cond claim status"

    let aliasClaim? := s1.claimStatuses.find? fun c => c.claim == "V11Demo.alias_subtype_cond"
    match aliasClaim? with
    | some c =>
      check (!c.unconditional) "alias_subtype_cond (abbrev Positive) must be marked conditional"
      check (c.actingPremises.any fun p => hasSubstr p "Subtype") s!"expected Subtype in {c.actingPremises}"
    | none => throw <| IO.userError "missing alias_subtype_cond claim status"

    -- Verify SCHEMA-MISMATCH when comparing v4 report against v5 report (no bogus STATEMENT-CHANGED)
    let jV4 : AuditResult := { jA with schema := "lean-cut-certificate/v4" }
    let repSchema := Diff.compareCertificates jV4 jA
    check (repSchema.verdict == "FAIL") "v4 vs v5 diff must FAIL"
    check (repSchema.regressions.any fun x => x.tag == "SCHEMA-MISMATCH") "SCHEMA-MISMATCH must be reported"
    check (!(repSchema.regressions.any fun x => x.tag == "STATEMENT-CHANGED")) "SCHEMA-MISMATCH must not emit bogus STATEMENT-CHANGED"

    -- Verify SCHEMA-MISMATCH even when schema matches (v5) and only a non-first fingerprint has 16-char length!
    let mut mixedThms := jA.theoremFingerprints
    if h : 1 < mixedThms.size then
      let t1 := mixedThms[1]
      mixedThms := mixedThms.set 1 { t1 with typeSha256 := takeStr t1.typeSha256 16 }
    let jMixed : AuditResult := { jA with theoremFingerprints := mixedThms }
    let repMixed := Diff.compareCertificates jMixed jA
    check (repMixed.regressions.any fun x => x.tag == "SCHEMA-MISMATCH") "mixed 16-char fingerprint must report SCHEMA-MISMATCH"
    check (!(repMixed.regressions.any fun x => x.tag == "STATEMENT-CHANGED")) "mixed fingerprint mismatch must not emit bogus STATEMENT-CHANGED"

    -- Verify --allow-native-decide works in Diff.compareCertificates
    let jWithNative : AuditResult := { jA with nativeDecideHits := #["V11Demo.imp_cond"] }
    let repNatFail := Diff.compareCertificates jA jWithNative (allowNativeDecide := false)
    check (repNatFail.regressions.any fun x => x.tag == "NEW-NATIVE-DECIDE") "NEW-NATIVE-DECIDE must fail by default"
    let repNatAllow := Diff.compareCertificates jA jWithNative (allowNativeDecide := true)
    check (!(repNatAllow.regressions.any fun x => x.tag == "NEW-NATIVE-DECIDE")) "--allow-native-decide must suppress NEW-NATIVE-DECIDE"

    -- Diff strict seam vs audit-only: MUST catch SEAM-SECTION-REMOVED!
    let dDrop := tmp / "diff_drop_seam.json"
    let rD1 ← runCmd bin.toString #["diff", "--strict", "--json", dDrop.toString, cSeamStrict.toString, cAudit.toString]
    check (rD1.exitCode == 1) "dropping seam section must fail strict diff"
    let repDrop : DiffReport ← match Json.parse (← IO.FS.readFile dDrop) >>= fromJson? with
      | .ok v => pure v | .error e => throw <| IO.userError e
    check (repDrop.regressions.any fun x => x.tag == "SEAM-SECTION-REMOVED") "SEAM-SECTION-REMOVED must be reported"

    -- Diff strict seam vs weakened seam: MUST catch STRICT-BOUNDARY-WEAKENED, NEW-ALLOWED-ESCAPE, NEW-ALLOWED-PREMISE, REFUSAL-FAILED
    let dWeak := tmp / "diff_weak_seam.json"
    let rD2 ← runCmd bin.toString #["diff", "--strict", "--json", dWeak.toString, cSeamStrict.toString, cSeamWeak.toString]
    check (rD2.exitCode == 1) "weakening seam manifest must fail strict diff"
    let repWeak : DiffReport ← match Json.parse (← IO.FS.readFile dWeak) >>= fromJson? with
      | .ok v => pure v | .error e => throw <| IO.userError e
    check (repWeak.regressions.any fun x => x.tag == "STRICT-BOUNDARY-WEAKENED") "STRICT-BOUNDARY-WEAKENED must be reported"
    check (repWeak.regressions.any fun x => x.tag == "NEW-ALLOWED-ESCAPE") "NEW-ALLOWED-ESCAPE must be reported"
    check (repWeak.warnings.any fun x => x.tag == "NEW-ALLOWED-PREMISE") "NEW-ALLOWED-PREMISE must be reported"
    check (repWeak.regressions.any fun x => x.tag == "REFUSAL-FAILED") "missing stub refusal must report REFUSAL-FAILED (not REFUSAL-BYPASSED)"

    IO.println "[PASS] testV11Upgrades"
  finally
    rmTree tmp

def testV12ShortcutAndSorryFilter (bin : System.FilePath) : IO Unit := do
  let tmp := System.FilePath.mk "/tmp/leancut_test_v12"
  rmTree tmp
  IO.FS.createDirAll tmp
  try
    let demoFile := tmp / "V12Demo.lean"
    let demoSrc := String.intercalate "\n" [
      "namespace V12Demo",
      "",
      "structure PairBox where",
      "  a : Nat",
      "  b : Nat",
      "",
      "-- 1. Proof needlessly uses Classical.choice when `rfl` proves it directly (0 axioms)",
      "theorem rfl_drops_classical (n : Nat) : n + 0 = n := by",
      "  cases Classical.em (n = 0) with",
      "  | inl _ => rfl",
      "  | inr _ => rfl",
      "",
      "-- 2. Universe-polymorphic theorem needlessly using Classical.choice when `rfl` proves it",
      "theorem poly_rfl_drops_classical.{u} {α : Type u} (x : α) : x = x := by",
      "  cases Classical.em True with",
      "  | inl _ => rfl",
      "  | inr _ => rfl",
      "",
      "-- 3. Closed proposition using Classical.choice when `decide` proves it with 0 axioms",
      "theorem decide_drops_classical : ∀ x : Fin 4, x.val < 4 := by",
      "  cases Classical.em True with",
      "  | inl _ => intro x; exact x.isLt",
      "  | inr _ => intro x; exact x.isLt",
      "",
      "-- 4. Arithmetic theorem using Classical.choice when `omega` proves it constructively (0 axioms)",
      "theorem omega_drops_classical (a b c : Nat) (h : a ≤ b) : a + c ≤ b + c + 1 := by",
      "  cases Classical.em (a = 0) with",
      "  | inl _ => omega",
      "  | inr _ => omega",
      "",
      "-- 5. Pure 0-axiom bloated proof (>= 40 DAG nodes) collapsing to `rfl` (>= 4x DAG compression)",
      "theorem bloated_rfl_4x (a : Nat) : a + 0 = a := by",
      "  have h1 : a + 0 = a := Nat.add_zero a",
      "  have h2 : (a + 0) + 0 = a + 0 := Nat.add_zero (a + 0)",
      "  have h3 : ((a + 0) + 0) + 0 = (a + 0) + 0 := Nat.add_zero ((a + 0) + 0)",
      "  have h4 : a + 0 = (a + 0) + 0 := h2.symm",
      "  have h5 : (a + 0) + 0 = ((a + 0) + 0) + 0 := h3.symm",
      "  exact Eq.trans h4 (Eq.trans h5 (Eq.trans h3 (Eq.trans h2 h1)))",
      "",
      "-- 6. Clean small proofs & already-omega proofs must NOT trigger SHORTCUT-PROOF",
      "theorem clean_small (n : Nat) : n + 0 = n := rfl",
      "theorem already_omega (a b : Nat) (h : a ≤ b) : a + 1 ≤ b + 2 := by omega",
      "",
      "-- 6b. Adversarial indirect circularity via Decidable instance referencing the target theorem",
      "--     MUST be rejected by transitive circularity check (never accepted as SHORTCUT-PROOF!)",
      "inductive CircularProp : Prop where",
      "  | intro : (∀ a b : Nat, a + b = b + a) → CircularProp",
      "theorem circular_target : CircularProp := CircularProp.intro fun a b => by",
      "  have h1 : a + 0 = a := Nat.add_zero a",
      "  have h2 : b + 0 = b := Nat.add_zero b",
      "  have h3 : (a + b) + 0 = a + b := Nat.add_zero (a + b)",
      "  have h4 : (b + a) + 0 = b + a := Nat.add_zero (b + a)",
      "  rw [← h3, ← h4, h3, h4, ← h1, ← h2, h1, h2]",
      "  exact Nat.add_comm a b",
      "instance instDecCircularProp : Decidable CircularProp := isTrue circular_target",
      "",
      "-- 6c. Large finite domains nested inside And / Exists / def wrapper MUST be skipped by `decide`",
      "def BigDefProp : Prop := ∀ x : Fin 65536, x.val < 65536",
      "theorem big_def_no_decide : BigDefProp := by",
      "  cases Classical.em True with",
      "  | inl _ => intro x; exact x.isLt",
      "  | inr _ => intro x; exact x.isLt",
      "theorem big_and_no_decide : True ∧ ∀ x : Fin 65536, x.val < 65536 := by",
      "  cases Classical.em True with",
      "  | inl _ => exact ⟨trivial, fun x => x.isLt⟩",
      "  | inr _ => exact ⟨trivial, fun x => x.isLt⟩",
      "theorem big_exists_no_decide : ∃ x : Fin 65536, x.val = 65535 := by",
      "  cases Classical.em True with",
      "  | inl _ => exact ⟨⟨65535, by decide⟩, rfl⟩",
      "  | inr _ => exact ⟨⟨65535, by decide⟩, rfl⟩",
      "",
      "-- 7. `sorry`-tainted theorems must be caught in Level 1 (sorryHits) ONLY,",
      "--    NOT flood Level 2 (unusedExplicitProp, transitiveUnusedExplicitProp, structFieldHits).",
      "--    Notice `p.b` is genuinely unused in BOTH type and proof of `sorry_helper`!",
      "theorem sorry_helper (p : PairBox) (h : p.a > 0) : p.a ≥ 0 := by sorry",
      "theorem caller_of_sorry (p : PairBox) (h : p.a > 0) : p.a ≥ 0 := sorry_helper p h",
      "",
      "-- 8. Non-sorry unused explicit Prop AND unused struct field MUST still be caught in Level 2",
      "theorem real_unused_prop (h : 1 = 1) (n : Nat) : n = n := rfl",
      "theorem real_unused_field (p : PairBox) : p.a = p.a := rfl",
      "",
      "end V12Demo"
    ]
    IO.FS.writeFile demoFile demoSrc
    let comp ← runCmd "lean" #["-R", tmp.toString, "-o", (tmp / "V12Demo.olean").toString, demoFile.toString] (cwd := some tmp)
    check (comp.exitCode == 0) s!"failed to compile V12Demo.lean:\n{comp.stderr}"

    let certPath := tmp / "v12_audit.json"
    let r ← runCmd bin.toString #[
      "audit", "--cert", certPath.toString, "--label", "v12-demo", "V12Demo"
    ] (env := #[("LEAN_PATH", some tmp.toString)])
    check (r.exitCode == 0) s!"audit V12Demo failed:\n{r.stderr}\n{r.stdout}"

    let txt ← IO.FS.readFile certPath
    let res : AuditResult ← match Json.parse txt >>= fromJson? with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"parse v12 cert failed: {e}"

    -- Check SHORTCUT-PROOF positive hits
    let findShortcut (n : String) := res.shortcutProofHits.find? fun h => h.theoremName == n
    match findShortcut "V12Demo.rfl_drops_classical" with
    | some h =>
      check (h.tactic == "rfl") s!"expected rfl for rfl_drops_classical, got {h.tactic}"
      check (h.droppedAxioms.contains "Classical.choice") s!"expected Classical.choice dropped, got {h.droppedAxioms}"
    | none => throw <| IO.userError s!"missing SHORTCUT-PROOF for rfl_drops_classical; hits={res.shortcutProofHits.map (·.theoremName)}"

    match findShortcut "V12Demo.poly_rfl_drops_classical" with
    | some h =>
      check (h.tactic == "rfl") s!"expected rfl for poly_rfl_drops_classical, got {h.tactic}"
      check (h.droppedAxioms.contains "Classical.choice") s!"expected Classical.choice dropped for poly, got {h.droppedAxioms}"
    | none => throw <| IO.userError "missing SHORTCUT-PROOF for universe-polymorphic poly_rfl_drops_classical"

    match findShortcut "V12Demo.decide_drops_classical" with
    | some h =>
      check (h.tactic == "decide") s!"expected decide for decide_drops_classical, got {h.tactic}"
      check (h.droppedAxioms.contains "Classical.choice") s!"expected Classical.choice dropped for decide, got {h.droppedAxioms}"
    | none => throw <| IO.userError "missing SHORTCUT-PROOF for decide_drops_classical"

    match findShortcut "V12Demo.omega_drops_classical" with
    | some h =>
      check (h.tactic == "omega") s!"expected omega for omega_drops_classical, got {h.tactic}"
      check (h.droppedAxioms.contains "Classical.choice") s!"expected Classical.choice dropped for omega, got {h.droppedAxioms}"
    | none => throw <| IO.userError s!"missing SHORTCUT-PROOF for omega_drops_classical; hits={res.shortcutProofHits.map (·.theoremName)}"

    match findShortcut "V12Demo.bloated_rfl_4x" with
    | some h =>
      check (h.tactic == "rfl") s!"expected rfl for bloated_rfl_4x, got {h.tactic}"
      check (h.droppedAxioms.isEmpty) s!"expected 0 dropped axioms for bloated_rfl_4x, got {h.droppedAxioms}"
      check (h.origDag >= 40 && h.shortcutDag * 4 <= h.origDag)
        s!"expected >=4x compression for bloated_rfl_4x, got {h.origDag} -> {h.shortcutDag}"
    | none => throw <| IO.userError s!"missing SHORTCUT-PROOF for bloated_rfl_4x; hits={res.shortcutProofHits.map (·.theoremName)}"

    -- Check SHORTCUT-PROOF negative controls (including adversarial indirect circularity via Decidable!)
    check (findShortcut "V12Demo.clean_small").isNone "clean_small must not trigger SHORTCUT-PROOF"
    check (findShortcut "V12Demo.already_omega").isNone "already_omega must not trigger SHORTCUT-PROOF"
    check (findShortcut "V12Demo.sorry_helper").isNone "sorry_helper must not trigger SHORTCUT-PROOF"
    check (findShortcut "V12Demo.circular_target").isNone
      "indirect circularity via `instance : Decidable CircularProp := isTrue circular_target` must be rejected!"
    check (findShortcut "V12Demo.big_def_no_decide").isNone
      "def-wrapped Fin 65536 must be skipped by bounded decide guard"
    check (findShortcut "V12Demo.big_and_no_decide").isNone
      "And-nested Fin 65536 must be skipped by bounded decide guard"
    check (findShortcut "V12Demo.big_exists_no_decide").isNone
      "Exists over Fin 65536 must be skipped by bounded decide guard"

    -- Check sorryAx Level 2 filter (with genuine unused struct field `p.b` control)
    check (res.sorryHits.contains "V12Demo.sorry_helper") "sorry_helper must be in sorryHits"
    check (res.sorryHits.contains "V12Demo.caller_of_sorry") "caller_of_sorry must be in sorryHits"
    check (!(res.unusedExplicitProp.any fun h => h.theoremName == "V12Demo.sorry_helper"))
      "sorry_helper must be filtered from unusedExplicitProp"
    check (!(res.unusedExplicitProp.any fun h => h.theoremName == "V12Demo.caller_of_sorry"))
      "caller_of_sorry must be filtered from unusedExplicitProp"
    check (!(res.transitiveUnusedExplicitProp.any fun h => h.theoremName == "V12Demo.caller_of_sorry"))
      "caller_of_sorry must be filtered from transitiveUnusedExplicitProp"
    check (!(res.structFieldHits.any fun h => h.theoremName == "V12Demo.sorry_helper" || h.theoremName == "V12Demo.caller_of_sorry"))
      "sorry-tainted theorems must be filtered from structFieldHits"
    check (res.unusedExplicitProp.any fun h => h.theoremName == "V12Demo.real_unused_prop")
      "non-sorry real_unused_prop must still be caught in unusedExplicitProp"
    check (res.structFieldHits.any fun h => h.theoremName == "V12Demo.real_unused_field" && h.unused.contains "b")
      "non-sorry real_unused_field must still be caught in structFieldHits (unused=[b])"

    -- Check Diff NEW-SHORTCUT-PROOF and FIXED-SHORTCUT-PROOF
    let baseClean : AuditResult := { res with shortcutProofHits := #[] }
    let repNew := Diff.compareCertificates baseClean res
    check (repNew.warnings.any fun w => w.tag == "NEW-SHORTCUT-PROOF") "diff must report NEW-SHORTCUT-PROOF"
    let repFix := Diff.compareCertificates res baseClean
    check (repFix.improvements.any fun w => w.tag == "FIXED-SHORTCUT-PROOF") "diff must report FIXED-SHORTCUT-PROOF"

    -- Check legacy v5 JSON (missing `shortcutProofHits` key) loads cleanly via `loadCertificateFile`
    -- and produces a clean `SCHEMA-MISMATCH` against v6!
    let legacyPath := tmp / "legacy_v5.json"
    let rawJson ← match Json.parse txt with
      | .ok j => pure j
      | .error e => throw <| IO.userError e
    let legacyJson := match rawJson with
      | .obj kvs =>
        let kvs1 := (kvs.erase "shortcutProofHits").insert "schema" (Json.str "lean-cut-certificate/v5")
        Json.obj kvs1
      | other => other
    IO.FS.writeFile legacyPath legacyJson.pretty
    let loadedLegacy ← Diff.loadCertificateFile legacyPath
    check (loadedLegacy.schema == "lean-cut-certificate/v5") "legacy v5 cert must preserve schema=v5"
    let repLegacy := Diff.compareCertificates loadedLegacy res
    check (repLegacy.verdict == "FAIL") "v5 vs v6 diff must FAIL"
    check (repLegacy.regressions.any fun x => x.tag == "SCHEMA-MISMATCH") "v5 vs v6 diff must emit SCHEMA-MISMATCH"

    IO.println "[PASS] testV12ShortcutAndSorryFilter"
  finally
    rmTree tmp

def testV13AxiomCutAndAutoSW4 (bin : System.FilePath) : IO Unit := do
  let tmp := System.FilePath.mk "/tmp/leancut_test_v13"
  rmTree tmp
  IO.FS.createDirAll tmp
  try
    let demoFile := tmp / "V13Demo.lean"
    let demoSrc := String.intercalate "\n" [
      "namespace V13Demo",
      "",
      "-- 1. Phantom Axiom Root + direct downstream + def-bridged downstream (`root -> def bridge -> child`)",
      "theorem root_phantom (n : Nat) : n + 0 = n := by",
      "  cases Classical.em (n = 0) with",
      "  | inl _ => rfl",
      "  | inr _ => rfl",
      "",
      "def bridgeDef (n : Nat) : { k : Nat // k = n } := ⟨n + 0, root_phantom n⟩",
      "",
      "theorem downstream_1 (n : Nat) : (n + 0) + 0 = n := by",
      "  exact Eq.trans (congrArg (· + 0) (root_phantom n)) (root_phantom n)",
      "",
      "theorem downstream_via_def (n : Nat) : (bridgeDef n).val = n := (bridgeDef n).property",
      "",
      "-- 2. Auto-SW4 weak vs strong spec + alreadyZero negative control",
      "def sanitizeWeak (x : Nat) : Nat := if x > 100 then 100 else x",
      "theorem sanitizeWeak_le (x : Nat) : sanitizeWeak x ≤ x := by",
      "  simp only [sanitizeWeak]; split <;> omega",
      "",
      "def sanitizeStrong (x : Nat) : Nat := if x > 100 then 100 else x",
      "theorem sanitizeStrong_le (x : Nat) : sanitizeStrong x ≤ x := by",
      "  simp only [sanitizeStrong]; split <;> omega",
      "theorem sanitizeStrong_cap (x : Nat) : sanitizeStrong x ≤ 100 := by",
      "  simp only [sanitizeStrong]; split <;> omega",
      "theorem sanitizeStrong_5 : sanitizeStrong 5 = 5 := rfl",
      "",
      "def idStep (x : Nat) : Nat := x",
      "theorem idStep_eq (x : Nat) : idStep x = x := rfl",
      "",
      "def main (x : Nat) : Nat := sanitizeWeak x + sanitizeStrong x + idStep x",
      "theorem main_nonneg (x : Nat) : main x ≤ x + x + x := by",
      "  simp only [main, idStep]",
      "  have h1 := sanitizeWeak_le x",
      "  have h2 := sanitizeStrong_le x",
      "  omega",
      "",
      "end V13Demo"
    ]
    IO.FS.writeFile demoFile demoSrc
    let comp ← runCmd "lean" #["-R", tmp.toString, "-o", (tmp / "V13Demo.olean").toString, demoFile.toString] (cwd := some tmp)
    check (comp.exitCode == 0) s!"failed to compile V13Demo.lean:\n{comp.stdout}\n{comp.stderr}"

    let certPath := tmp / "v13_seam.json"
    let r ← runCmd bin.toString #[
      "seam", "--entry", "V13Demo.main", "--cert", certPath.toString, "--label", "v13-demo", "V13Demo"
    ] (env := #[("LEAN_PATH", some tmp.toString)])
    check (r.exitCode == 0) s!"seam V13Demo failed:\n{r.stderr}\n{r.stdout}"

    let txt ← IO.FS.readFile certPath
    let res : AuditResult ← match Json.parse txt >>= fromJson? with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"parse v13 cert failed: {e}"

    -- Check Axiom Cut & Phantom Root cascade
    let some choiceCut := res.axiomCut.find? (fun c => c.axiomName == "Classical.choice")
      | throw <| IO.userError s!"missing Classical.choice in axiomCut: {res.axiomCut.map (·.axiomName)}"
    check (choiceCut.totalAffected == 3) s!"expected 3 Classical.choice affected, got {choiceCut.totalAffected}"
    check (choiceCut.inheritedCount == 2) s!"expected 2 inherited, got {choiceCut.inheritedCount}"
    check (choiceCut.rootCount == 1) s!"expected 1 local root, got {choiceCut.rootCount}"
    check (choiceCut.phantomRootCount == 1) s!"expected 1 phantom root, got {choiceCut.phantomRootCount}"
    let some topR := choiceCut.topRoots[0]? | throw <| IO.userError "missing top root in Classical.choice axiomCut"
    check (topR.theoremName == "V13Demo.root_phantom") s!"expected root_phantom, got {topR.theoremName}"
    check (topR.downstreamAffected == 2) s!"expected downstreamAffected=2, got {topR.downstreamAffected}"
    check topR.shortcutDropsAxiom "root_phantom must be flagged as shortcutDropsAxiom=true"
    check (topR.shortcutTactic == some "rfl") s!"expected shortcutTactic=some rfl, got {topR.shortcutTactic}"

    -- Check Auto-SW4 mutant synthesis & refutation
    let some s := res.seam | throw <| IO.userError "missing seam section in v13 cert"
    let findAuto (n : String) := s.autoMutantChecks.find? fun a => a.defName == n

    match findAuto "V13Demo.sanitizeWeak" with
    | some a =>
      check (a.survivedMutants.contains "fun _ => 0") s!"expected fun _ => 0 to survive sanitizeWeak; got {a.survivedMutants}"
      check (a.survivedMutants.contains "arg#1 (id)") s!"expected alpha-invariant arg#1 (id) to survive sanitizeWeak; got {a.survivedMutants}"
      check (a.refutedMutants.contains "fun _ => 1") s!"expected fun _ => 1 to be refuted by sanitizeWeak; got {a.refutedMutants}"
    | none => throw <| IO.userError "missing Auto-SW4 entry for sanitizeWeak"

    match findAuto "V13Demo.sanitizeStrong" with
    | some a =>
      check a.survivedMutants.isEmpty s!"expected 0 survived mutants for sanitizeStrong, got {a.survivedMutants}"
      check (a.refutedMutants.contains "fun _ => 0") s!"expected fun _ => 0 refuted for sanitizeStrong; got {a.refutedMutants}"
      check (a.refutedMutants.contains "fun _ => 1") s!"expected fun _ => 1 refuted for sanitizeStrong; got {a.refutedMutants}"
      check (a.refutedMutants.contains "arg#1 (id)") s!"expected arg#1 (id) refuted for sanitizeStrong; got {a.refutedMutants}"
    | none => throw <| IO.userError "missing Auto-SW4 entry for sanitizeStrong"

    match findAuto "V13Demo.idStep" with
    | some a =>
      check a.survivedMutants.isEmpty s!"fun x => x is defEq to idStep and must NOT be flagged as survived mutant; got {a.survivedMutants}"
      check (a.refutedMutants.contains "fun _ => 0") "fun _ => 0 must be refuted for idStep"
      check (a.refutedMutants.contains "fun _ => 1") "fun _ => 1 must be refuted for idStep"
    | none => throw <| IO.userError "missing Auto-SW4 entry for idStep"

    -- Check Diff: (a) omitting Auto-SW4 checks emits AUTO-SW4-SKIPPED (NOT FIXED-AUTO-MUTANT-SURVIVED!),
    --             (b) moving a mutant from survived -> refuted emits FIXED-AUTO-MUTANT-SURVIVED,
    --             (c) adding a newly surviving mutant emits NEW-AUTO-MUTANT-SURVIVED!
    let sSkipped : SeamReport := { s with autoMutantChecks := #[] }
    let repSkip := Diff.compareCertificates res { res with seam := some sSkipped }
    check (repSkip.warnings.any fun w => w.tag == "AUTO-SW4-SKIPPED") "omitting Auto-SW4 must warn AUTO-SW4-SKIPPED"
    check (!(repSkip.improvements.any fun w => w.tag == "FIXED-AUTO-MUTANT-SURVIVED"))
      "omitting Auto-SW4 must NOT falsely credit FIXED-AUTO-MUTANT-SURVIVED"

    let sRefutedAll : SeamReport := {
      s with
      autoMutantChecks := s.autoMutantChecks.map fun a =>
        { a with survivedMutants := #[], refutedMutants := a.refutedMutants ++ a.survivedMutants }
    }
    let headRefuted : AuditResult := { res with seam := some sRefutedAll }
    let repNew := Diff.compareCertificates headRefuted res
    check (repNew.warnings.any fun w => w.tag == "NEW-AUTO-MUTANT-SURVIVED") "diff must report NEW-AUTO-MUTANT-SURVIVED"
    let repFix := Diff.compareCertificates res headRefuted
    check (repFix.improvements.any fun w => w.tag == "FIXED-AUTO-MUTANT-SURVIVED")
      "diff must report FIXED-AUTO-MUTANT-SURVIVED when head actually REFUTED the mutant"

    -- Check direct ill-typed mutant rejected by `Semantic.checkExprRefusalIO` BEFORE betaReduce!
    initSearchPath (← findSysroot)
    let prevSp ← searchPathRef.get
    searchPathRef.set (tmp :: prevSp)
    let badOut ← try
      let envV13 ← importModules #[{ module := `V13Demo }] {} 0
      let some (.thmInfo tiWeak) := envV13.find? `V13Demo.sanitizeWeak_le
        | throw <| IO.userError "missing V13Demo.sanitizeWeak_le"
      let badBoolMut := Expr.lam `b (.const ``Bool []) (mkNatLit 0) .default
      Semantic.checkExprRefusalIO envV13 tiWeak.type `V13Demo.sanitizeWeak badBoolMut (fun _ => false)
    finally
      searchPathRef.set prevSp
    match badOut with
    | .invalidType => pure ()
    | _ => throw <| IO.userError "ill-typed Bool->Nat mutant for Nat->Nat def must return invalidType (not refuted!)"

    -- Check legacy v6 seam JSON (missing `axiomCut` & `seam.autoMutantChecks`) loads cleanly -> SCHEMA-MISMATCH
    let legacyPath := tmp / "legacy_v6_seam.json"
    let rawJson ← match Json.parse txt with | .ok j => pure j | .error e => throw <| IO.userError e
    let legacyJson := match rawJson with
      | .obj kvs =>
        let kvs1 := (kvs.erase "axiomCut").insert "schema" (Json.str "lean-cut-certificate/v6")
        let j1 := Json.obj kvs1
        match j1.getObjVal? "seam" with
        | .ok (.obj skvs) => j1.setObjVal! "seam" (Json.obj (skvs.erase "autoMutantChecks"))
        | _ => j1
      | other => other
    IO.FS.writeFile legacyPath legacyJson.pretty
    let loadedV6 ← Diff.loadCertificateFile legacyPath
    check (loadedV6.schema == "lean-cut-certificate/v6") "legacy v6 cert must preserve schema=v6"
    let repV6 := Diff.compareCertificates loadedV6 res
    check (repV6.verdict == "FAIL") "v6 vs v7 diff must FAIL"
    check (repV6.regressions.any fun x => x.tag == "SCHEMA-MISMATCH") "v6 vs v7 diff must emit SCHEMA-MISMATCH"

    IO.println "[PASS] testV13AxiomCutAndAutoSW4"
  finally
    rmTree tmp

def main : IO UInt32 := do
  let bin ← locateLeanCutBin
  IO.println s!"Running lean-cut v{LeanCut.version} native test suite using {bin}..."
  testSha256
  testManifestParser
  testControls bin
  testSeamAndVC111 bin
  testDiff bin
  testWeaken bin
  testInLeanSeamElab
  testV11Upgrades bin
  testV12ShortcutAndSorryFilter bin
  testV13AxiomCutAndAutoSW4 bin
  IO.println "\nAll 10 native lean-cut test suites PASSED."
  return 0
