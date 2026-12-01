# lean-cut

Lean 4 auditor for proof dependencies, unused hypotheses, and selected specification weaknesses.

`lean-cut` is a standalone Lean 4 Lake package with no external Lake dependencies. It runs either inside a Lean file during `lake build` (`#lean_cut_seam`) or as an external CLI (`.lake/build/bin/lean-cut` / `lake exe lean-cut`) over already-built `.olean` files.

## What it checks

- **Trust and dependencies:** Axiom usage (`sorryAx`, custom axioms, `native_decide`, `bv_decide`, `Classical.choice`, `propext`, `Quot.sound`), dependency counts ("what stands if you drop X"), **Axiom Cut** (local axiom-introducing bottleneck roots and phantom cascades removable via `SHORTCUT-PROOF`), runtime escapes (`unsafe`, `@[implemented_by]`, `@[extern]`), proof-term size/graph metrics, and kernel-verified `SHORTCUT-PROOF` detection (`rfl`, `assumption`, closed `decide`, `omega`).
- **Binders and hypotheses:** Direct and transitive unused `Prop` hypotheses (including `Prop` typeclass binders, separated from `instance` declarations, with `sorryAx`-tainted theorems filtered out of secondary Level 2 noise), unused structure fields, and bounded `Meta.check`-backed probes for vacuous premises, tautological goals, and redundant logical `Prop` hypotheses (both explicit `(h : P)` and non-typeclass implicit `{h : P}`).
- **Execution seam and diffs:** Reachability from executable entrypoints to covering theorems, bounded parametricity probes (`T → ∀ f, T[d := f]`), explicit counterexample refusals (`TargetDef := BadStubDef`), **Auto-SW4** (zero-config automatic synthesis of degenerate poison mutants such as `fun _ => 0`, `fun _ => false`, `fun x => x` checked across all covering theorems), and cross-commit JSON report diffs (`diff`) for statement/helper changes and regressions.

Some findings (such as `opaque` definitions, tautologies, or constant predicates) can be intentional depending on the codebase; `lean-cut` surfaces them for review or policy gating.

## Build and install

Tested on Lean `v4.35.0` and `v4.36.0` (pinned to `v4.36.0` in `lean-toolchain`):

```bash
git clone https://github.com/DanielSwift1992/lean-cut.git
cd lean-cut
lake build
lake test
```

After building from a clone, the binary is at `.lake/build/bin/lean-cut`.

To use `#lean_cut_seam` or `lake exe lean-cut` with your project's exact Lean toolchain, add it in `lakefile.toml`:

```toml
[[require]]
name = "lean-cut"
git = "https://github.com/DanielSwift1992/lean-cut"
rev = "v1.3.0"
```

## Quick start

### 1. In-Lean seam check (`#lean_cut_seam`)

```lean
import LeanCut.Elab

namespace Example
def parseRaw (x : Nat) : Nat := x + 2
def coreStep (x : Nat) : Nat := x + 1
def zeroStub (_x : Nat) : Nat := 0
def main (x : Nat) : Nat := coreStep (parseRaw x)

theorem coreStep_gt (x : Nat) : coreStep x > x := by simp [coreStep]
theorem main_gt (x : Nat) : main x > x := by simp [main, coreStep, parseRaw]; omega

#lean_cut_seam
  entries  := [Example.main]
  claims   := [Example.main_gt, Example.coreStep_gt]
  refusals := [Example.coreStep := Example.zeroStub]
  premises := [Example.parseRaw]
  strict_boundary := true
end Example
```

Lean resolves all constant names and checks definitional type equality (`isDefEq`) for each `TargetDef := BadStub` refusal during elaboration; `#lean_cut_seam` then audits the live `Environment` in-process and fails compilation on audit, claim, refusal, or (under `strict_boundary := true`) boundary failures.

### 2. CLI audit, seam, and PR diff

Target modules must already be built (`lake build`) before running the CLI; `--project` resolves `LEAN_PATH` via `lake env`.

```bash
# Audit compiled modules and write JSON details + Markdown summary
lake exe lean-cut audit --project /path/to/project --strict \
  --cert audit.json --markdown audit.md MyProject

# Seam check using lean-cut.toml in the project root (or --manifest FILE)
lake exe lean-cut seam --project /path/to/project --strict \
  --cert seam.json --markdown seam.md

# Compare two JSON reports across commits
lake exe lean-cut diff --strict base-cert.json head-cert.json
```

If running directly from a clone of `lean-cut`, replace `lake exe lean-cut` with `.lake/build/bin/lean-cut`.

## GitHub Actions

Ensure your target Lean project is built in a prior step, then run:

```yaml
- uses: DanielSwift1992/lean-cut@v1.3.0
  with:
    project: .
    modules: MyProject
    strict: "true"
    # Optional: pass a saved base JSON report to run PR diff automatically
    # base-cert: base-report.json
```

If `lean-cut.toml` exists in `project` (or `manifest` / `entry` is set), the action runs `seam`; otherwise it runs `audit`. When `base-cert` is provided, it also runs `diff` against that base report. It builds `lean-cut` against the project's `lean-toolchain`, writes the JSON/Markdown outputs, and appends the Markdown summaries to `GITHUB_STEP_SUMMARY` even when the step fails.

## Guarantees and limits

- **What is checked directly from `.olean` / `Environment` terms:** Axiom dependencies (`Lean.collectAxioms`), per-axiom dependency counts (measuring current proof terms; a theorem that depends on an axiom may still have an alternative proof without it), binder liveness, structure field projections, call-graph reachability from `entries`, target runtime escapes, and alpha-invariant statement/helper fingerprints.
- **What positive witnesses mean:** Findings of `SEMANTIC-VACUOUS`, `TAUTOLOGY-GOAL`, `SEMANTIC-REDUNDANT`, `PARAMETRIC-SPEC`, and the refusal statuses `BYPASSED` and `REFUTED` are backed by concrete proof terms accepted by `Lean.Meta.check`. Findings of `SHORTCUT-PROOF` are verified by Lean's kernel (`Lean.addDecl` in an isolated state) on the exact original theorem type and universe parameters, rejecting any candidate that adds an axiom.
- **What a clean run does *not* prove:**
  - A successful replacement probe (`T → ∀ f, T[d := f]`) demonstrates parametricity. An unsuccessful probe is inconclusive; it does not establish specification strength or completeness. `VERIFIED-BRIDGE` means no issues were detected by the implemented checks and no parametricity witness was found.
  - Absence of `SEMANTIC-VACUOUS` or `SEMANTIC-REDUNDANT` does not prove premise satisfiability, non-redundancy, or call-site transfer of preconditions.
  - Transitive axiom dependencies are collected across imported dependencies via `Lean.collectAxioms`, but binder, semantic, runtime-escape, and seam checks inspect only the audited target modules — not external Lake dependencies, `IO` primitives, C/runtime code behind `@[extern]`, prose outside Lean types, or the Lean kernel/compiler itself.
  - Compiled `.olean` files are specific to the exact Lean 4 release; `lean-cut` must be built with the target project's Lean toolchain.

See [docs/REFERENCE.md](docs/REFERENCE.md) for `lean-cut.toml` syntax, seam and refusal statuses, `diff` regression tags, `weaken` (iterative unused `Prop` typeclass removal), and exact solver/scanner bounds.

## License

Apache 2.0. See [LICENSE](LICENSE).
