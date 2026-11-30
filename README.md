# lean-cut

Kernel-term auditor, execution-to-proof boundary checker, PR diff gate, and typeclass weakener for Lean 4.

## Problem

A green `lake build` guarantees that a proof term matches its type. It does not check whether the proof actually depended on its hypotheses, whether premises are jointly redundant or contradictory, whether dead hypotheses are hidden across helper lemmas, whether a PR quietly changed a theorem statement or helper definition, or whether the proven theorems actually cover the code executed from `main`.

All five cases below pass `lake build`, `linter.unusedVariables`, and `#print axioms` with no warnings:

```lean
-- 1. Dead premise silenced with `have _ := h_safe` (or `simp_all` / `bv_omega`)
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe; omega

-- 2. Vacuous premise hidden behind a local definition (`h` is live in `omega`)
def ValidWindow (n : Nat) : Prop := n > 10 ∧ n < 5
theorem magic (n : Nat) (h : ValidWindow n) : n = 999 := by
  unfold ValidWindow at h; omega

-- 3. Overlapping / live-redundant premises (each leave-one-out redundant, not jointly droppable)
theorem overlap (n : Nat) (h1 : n > 10) (h2 : n > 10) : n > 5 := by
  cases n with
  | zero => exact absurd h1 (by decide)
  | succ _ => exact Nat.lt_trans (by decide : 5 < 10) h2

-- 4. Multi-hop dead premise forwarded through a helper lemma that ignores it
-- 5. Disconnected spec: theorems prove properties of `evalSpec`, while `main` runs `evalFast`
```

## Overview

`lean-cut` reads compiled `.olean` kernel environments directly via Lean's `MetaM` (`importAll := true`, including Lean 4.36 `module` files) and provides four commands:

1. **`lean-cut run`**: inspects elaborated proof terms after tactics finish, prunes dead `let`/`have` chains, computes whole-graph transitive binder and struct-field liveness across helper lemmas, checks trust-boundary escapes, runs bounded kernel-verified (`Meta.check`) probes for vacuous premises (with minimal contradictory core), tautological goals, and joint premise redundancy (minimal sufficient core and overlapping-premise detection), and writes a deterministic SHA-256 certificate.
2. **`lean-cut boundary`**: traces the executable call graph from entrypoint definitions (e.g. `main` or public API functions) and partitions reachable code into verified bridges, runtime trust escapes (`unsafe`, `@[implemented_by]`, `@[extern]`, `opaque`/`partial`), uncovered execution premises, and disconnected specifications whose definitions are unreachable from the entrypoint.
3. **`lean-cut diff`**: compares base and head certificates to catch new regressions, α-invariant theorem statement changes (`type_sha256`), helper spec-definition changes (`def_sha256`), deleted theorems, and proof-size blowups, while ignoring binder renames.
4. **`lean-cut weaken`**: removes unused `Prop`-typed typeclass binders from theorems in transitive waves (skipping `instance` search guards), rebuilding after each wave and rolling back automatically on build failure until a fixpoint is reached.

## Checks

| Scope | Severity | What it checks |
|---|---|---|
| **Trust boundary** | `FAIL` | Transitive `sorryAx` (including `private` helpers), custom axioms, `native_decide` / `bv_decide` / `trustCompiler` (configurable via `--allow-bv-decide` / `--allow-native-decide`), transitive `unsafe`, project-local `@[implemented_by]` (excluding compiler-generated `*.ctorIdx`) and `@[extern]` |
| **Spec & joint semantic cut** | `FAIL` / `WARN` | Constant-body / collapsed `True` or `False` project `def`s; kernel-verified vacuous premises with minimal contradictory core (MUS); tautological goals (`Q` without `Prop` premises); joint premise redundancy with minimal sufficient core and overlapping-premise detection; vacuous `False.elim`; syntactic self-identity goals (`e = e`, `e ↔ e`, `True`) |
| **Direct & transitive dead premises** | `FAIL` / `WARN` | Explicit `Prop` hypotheses silenced via `_h`, `intro _`, `have _ := h`, dead `have` chains, `simp_all`/`omega`, or multi-hop forwarding into dead helper slots (`FAIL`); unused theorem `Prop` typeclasses (`WARN`, fixable via `lean-cut weaken` with full cascade preview; `instance` search guards reported separately); direct and transitive unused structure fields across theorems and `def`s (`WARN`) |
| **Execution boundary & PR diff** | `FAIL` / `WARN` | `lean-cut boundary`: reachable `unsafe`/`@[implemented_by]`/`@[extern]`/`partial` escapes (`FAIL`), uncovered execution premises (excluding compiler-generated field getters), and disconnected specs (excluding trivial `e = e` theorems); `lean-cut diff`: α-invariant `STATEMENT-CHANGED`, `SPEC-DEF-CHANGED`, `THEOREM-REMOVED`, boundary regressions, and `tree / DAG` blowup hotspots |

## Quick start

Requires Python 3.10+ (no third-party Python dependencies) and an existing Lean 4 / Lake toolchain:

```bash
git clone https://github.com/DanielSwift1992/lean-cut
cd lean-cut
pip install -e .
```

Audit a compiled Lean 4 project (`lake build` must succeed first):

```bash
lean-cut run --project /path/to/your-lean-repo MyRootModule \
  --cert cut-certificate.json \
  --markdown cut-report.md \
  --strict
```

Check the execution-to-proof boundary from `main` (or an explicit `--entry`):

```bash
lean-cut boundary --project /path/to/your-lean-repo --entry MyApp.main MyRootModule --strict
```

Compare base and head certificates in a PR:

```bash
lean-cut diff base-cert.json head-cert.json --markdown pr-diff.md --strict
```

Preview or apply transitive typeclass weakening:

```bash
lean-cut weaken --project /path/to/your-lean-repo MyRootModule          # dry-run
lean-cut weaken --project /path/to/your-lean-repo MyRootModule --apply  # fixpoint waves + lake build
```

You can also run without installing via `PYTHONPATH=src python3 -m lean_cut ...`.

## GitHub Actions

```yaml
- name: Build Lean proofs
  run: lake build

- name: Kernel proof integrity gate
  uses: DanielSwift1992/lean-cut@main
  with:
    project: "."
    modules: "MyRootModule"
    strict: "true"
    # entry: "MyApp.main"
    # strict-boundary: "false"
    # allow-bv-decide: "true"
```

Writes `lean-cut-certificate.json` and publishes the Markdown report to `GITHUB_STEP_SUMMARY`.

## Testing and benchmarks

Tested on Lean `v4.35.0` and `v4.36.0` across 45,000+ compiled theorems:

- **Batteries (`v4.36.0`, 1,974 theorems):** 0 unused explicit `Prop` hypotheses and 0 unused `Prop` typeclass binders flagged.
- **Iris (`v4.36.0`, 7,980 theorems):** full kernel + semantic + transitive audit completes in **~34 seconds** with 0 false `TRUST-LEAK`s, 0 false vacuity/redundancy flags, and clean separation of theorem typeclasses vs `instance` search guards.
- **Unit test suite (`tests/`):** 4 test suites covering adversarial linter bypasses, spec collapse, vacuous MUS cores, joint vs overlapping premise redundancy, multi-hop transitive Prop and struct-field liveness, `instance` guard protection, PR spec-drift diffing, and split vs connected execution boundaries.
- **Throughput:** full kernel, semantic, and fingerprint audit on 1,612 theorems and 2,037 definitions runs in ~9 seconds.

Run the local test suite:

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## Limitations

- **Bounded semantic checks:** vacuity, tautology, and joint redundancy probes use a fixed per-theorem heartbeat budget and standard tactics (`omega`, `simp`, `decide`, `rfl`, `contradiction`). Every finding is verified by `Meta.check` (no false positives when reported), but deep domain-specific contradictions will not be found automatically.
- **Typeclass search guards:** an unused `Prop` typeclass binder on an `instance` declaration may intentionally restrict typeclass synthesis priority; `lean-cut` reports these separately and `lean-cut weaken` skips `instance` declarations by default.
- **Conservative structural analysis:** binder pairing stops on eta-contracted proof terms rather than guessing, and structures passed opaquely into non-target functions or `Eq.rec` are treated as escaped.
- **Boundary coverage is syntactic over statements:** `lean-cut boundary` verifies whether a clean theorem statement references a reachable executable definition (directly or through a `Prop` wrapper); it still cannot judge whether that theorem statement matches an informal specification.

## License

Apache-2.0
