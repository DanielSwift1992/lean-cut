# lean-cut

Kernel-term auditor, PR diff gate, and typeclass weakener for Lean 4.

## Problem

A green `lake build` guarantees that a proof term matches its type. It does not check whether the proof actually depended on its hypotheses, whether a premise is contradictory, whether a live hypothesis is redundant, or whether a PR quietly changed a theorem statement or a helper definition referenced in it.

All four examples below pass `lake build`, `linter.unusedVariables`, and `#print axioms` with no warnings:

```lean
-- 1. Dead premise silenced with `have _ := h_safe` (or `simp_all` / `bv_omega`)
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe; omega

-- 2. Vacuous premise hidden behind a local definition (`h` is live in `omega`)
def ValidWindow (n : Nat) : Prop := n > 10 ∧ n < 5
theorem magic (n : Nat) (h : ValidWindow n) : n = 999 := by
  unfold ValidWindow at h; omega

-- 3. Live but redundant premise (`h_fake` is referenced via `absurd`, yet unnecessary)
theorem sneaky (n : Nat) (h_real : n > 10) (h_fake : n % 2 = 0) : n > 5 := by
  by_cases hc : n % 2 = 0
  · omega
  · exact absurd h_fake hc

-- 4. Silent PR spec drift: weakening a theorem type or a helper `def` used in its statement
```

## Overview

`lean-cut` reads compiled `.olean` kernel environments directly via Lean's `MetaM` (`importAll := true`, including Lean 4.36 `module` files) and exposes three commands:

1. **`lean-cut run`**: inspects elaborated proof terms after tactics finish, prunes dead `let`/`have` chains, checks trust-boundary escapes and unused struct fields, runs bounded kernel-verified (`Meta.check`) probes for vacuous premises (`∀ x, ¬P x`), tautological goals (`Q` without `Prop` premises), and single-premise redundancy (`Q` without `hᵢ`), and writes a deterministic SHA-256 certificate.
2. **`lean-cut diff`**: compares base and head certificates to catch new regressions on existing codebases, α-invariant theorem statement changes (`type_sha256`), helper spec-definition changes (`def_sha256`), deleted theorems, and proof-size blowups, while ignoring binder renames.
3. **`lean-cut weaken`**: removes unused `Prop`-typed typeclass binders in transitive waves, rebuilding after each wave and rolling back automatically on build failure until a fixpoint is reached.

Example output on the adversarial test suite (`tests/controls.lean`):

```text
Verdict: FAIL  |  Cut Certificate SHA-256: 7b4e19c30a82f1d4...

  ! SORRY              Controls.cheat_hidden_sorry
  ! NATIVE-DECIDE      Controls.cheat_native_decide
  ! TRUST-LEAK         Controls.cheat_implemented_by_spec     (implemented_by=['Controls.checkedScore'])
  ! DEGEN-SPEC         Controls.cheat_collapsed_true_spec     (Controls.IsAuthorized: collapsed-True)
  ! SEMANTIC-VACUOUS   Controls.cheat_semantic_vacuous_def    (kernel proved ∀ x, ¬P x)
  ! TAUTOLOGY-GOAL     Controls.cheat_semantic_tautology      (kernel proved Q without Prop premises)
  ! SEMANTIC-REDUNDANT Controls.cheat_semantic_redundant_premise (redundant=['h_fake'])
  - UNUSED PROP        Controls.cheat_dead_have               (['h_safe'], dead-binding)
  ~ UNUSED FIELDS      Controls.cheat_unused_struct_field     (ctx: AuthCtx -> unused ['isAdmin', 'tokenValid'])
```

## Checks

| Scope | Severity | What it checks |
|---|---|---|
| **Trust boundary** | `FAIL` | Transitive `sorryAx` (including `private` helpers), custom axioms, `native_decide` / `bv_decide` / `trustCompiler` (configurable via `--allow-bv-decide` / `--allow-native-decide`), transitive `unsafe`, project-local `@[implemented_by]` and `@[extern]` |
| **Spec & semantic cut** | `FAIL` | Constant-body / collapsed `True` or `False` project `def`s; kernel-verified vacuous premises (`∀ x, ¬P x`), tautological goals (`Q` without `Prop` premises), and redundant single premises (`Q` without `hᵢ`); vacuous `False.elim` |
| **Dead premises** | `FAIL` / `WARN` | Explicit `Prop` hypotheses silenced via `_h`, `intro _`, `have _ := h`, dead `have` chains, or `simp_all`/`omega` (`FAIL`); unused `Prop` typeclasses (`WARN`, fixable via `lean-cut weaken`); unused structure fields, including through `._proof_*` helpers (`WARN`) |
| **PR diff & proof shape** | `FAIL` / `REPORT` | `lean-cut diff`: α-invariant `STATEMENT-CHANGED`, `SPEC-DEF-CHANGED`, `THEOREM-REMOVED`, new regressions (`FAIL`), and `BLOWUP-REGRESSION`; plus `tree / DAG` blowup hotspots, SCC cycles, rank, and bottleneck lemmas |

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
    # allow-bv-decide: "true"
```

Writes `lean-cut-certificate.json` and publishes the Markdown report to `GITHUB_STEP_SUMMARY`.

## Testing and benchmarks

Tested on Lean `v4.35.0` and `v4.36.0` across 45,000+ compiled theorems:

- **Batteries (`v4.36.0`, 1,974 theorems):** 0 unused explicit `Prop` hypotheses and 0 unused `Prop` typeclass binders flagged.
- **Adversarial test suite (`tests/`):** catches 16/16 linter-bypass, spec-collapse, semantic vacuity, tautology, and live-redundant-premise cases with 0/5 false positives on clean controls; detects statement changes, helper spec-def changes, and theorem deletions while ignoring α-renaming; weakens a 3-wave transitive typeclass chain to fixpoint.
- **Throughput:** full kernel, semantic, and fingerprint audit on 1,612 theorems and 2,037 definitions runs in ~9 seconds.

Run the local test suite:

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## Limitations

- **Bounded semantic checks:** vacuity, tautology, and redundancy probes use a fixed per-theorem heartbeat budget and standard tactics (`omega`, `simp`, `decide`, `rfl`, `contradiction`). Every finding is verified by `Meta.check` (no false positives when reported), but deep domain-specific contradictions will not be found automatically.
- **Typeclass search guards:** an unused `Prop` typeclass binder is not always safe to remove from an `instance` declaration if it intentionally restricts typeclass search (for example, priority-ordered instances in tactic frameworks).
- **Conservative structural analysis:** binder pairing stops on eta-contracted proof terms rather than guessing, and structures passed opaquely into unexpanded functions or `Eq.rec` are treated as escaped.
- **Formal vs. informal intent:** `lean-cut` checks properties of the compiled kernel terms and diffs between revisions; it cannot tell whether a formal definition accurately reflects an informal specification.

## License

Apache-2.0
