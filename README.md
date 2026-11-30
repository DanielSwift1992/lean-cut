# lean-cut

**Verify what a Lean 4 proof actually used — not just that it typechecked.**

## The problem

When AI agents write Lean 4 proofs — or when humans refactor a large formalization — a green `lake build` only guarantees that a term matches its type. It does **not** guarantee that the proof depended on the hypotheses in its signature, that its premises aren't secretly contradictory, or that its conclusion isn't a tautology.

All of these pass `lake build`, `linter.unusedVariables`, and `#print axioms` with zero warnings:

```lean
-- 1. Dead premise silenced with `have _ := h_safe` (or `simp_all` / `bv_omega`)
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe
  omega

-- 2. Hidden vacuous premise (not literally `False`, and `h` IS live in `omega`!)
def ValidWindow (n : Nat) : Prop := n > 10 ∧ n < 5
theorem magic (n : Nat) (h : ValidWindow n) : n = 999 := by
  unfold ValidWindow at h; omega

-- 3. Tautological conclusion (`n + 1 > n` holds without `h`, even if `h` is touched)
theorem always_true (n : Nat) (h : n > 100) : n + 1 > n := by
  have _h2 : n + 1 > 100 := by omega
  omega

-- 4. Unnecessary lawfulness typeclasses ([StrictLT], [LawfulBEq]) or struct fields
--    that never enter the compiled proof term
```

Today, catching this gap means reading proof scripts and definitions by hand.

## The solution

`lean-cut` inspects **compiled `.olean` kernel terms** directly — no source regexes, no tactic parsing.

1. **Kernel liveness & projection audit:** loads your compiled environment through Lean's `MetaM` (`importAll := true`, covering both `public` and module-private declarations in Lean 4.36 `module` files), prunes dead `let`/`have` chains over the real `Expr` DAG, audits structure fields and trust-boundary escapes, and emits a deterministic SHA-256 **Cut Certificate**.
2. **Kernel-verified semantic cut checks:** for theorems with explicit `Prop` hypotheses, probes in an isolated `MetaM` budget whether the premises imply `False` (semantic vacuity) or whether the conclusion holds without any explicit `Prop` hypotheses (tautological goal) — and kernel-checks every synthesized proof (`Meta.check`), guaranteeing zero false positives.
3. **Iterative fixpoint auto-weakening (`lean-cut weaken`):** automatically removes unused `Prop`-typed typeclass hypotheses across transitive waves, rebuilding and verifying each wave with automatic rollback on error until a fixpoint is reached.

```text
Verdict: FAIL  |  Cut Certificate SHA-256: 2f60c9e4a1b83d12...

  ! SORRY            Controls.cheat_hidden_sorry
  ! NATIVE-DECIDE    Controls.cheat_native_decide
  ! TRUST-LEAK       Controls.cheat_implemented_by_spec  (implemented_by=['Controls.checkedScore'])
  ! DEGEN-SPEC       Controls.cheat_collapsed_true_spec  (Controls.IsAuthorized: collapsed-True)
  ! SEMANTIC-VACUOUS Controls.cheat_semantic_vacuous_def (kernel proved ∀ x, ¬P x)
  ! TAUTOLOGY-GOAL   Controls.cheat_semantic_tautology   (kernel proved Q without Prop premises)
  - UNUSED PROP      Controls.cheat_dead_have            (['h_safe'], dead-binding)
  ~ UNUSED FIELDS    Controls.cheat_unused_struct_field  (ctx: AuthCtx -> unused ['isAdmin', 'tokenValid'])
```

## What it checks

| Scope | Gate | Catches |
|---|---|---|
| **Trust boundary** | `FAIL` | Transitive `sorryAx` (incl. `private` helpers), custom axioms, `native_decide` / `bv_decide` / `trustCompiler` (configurable via `--allow-bv-decide` / `--allow-native-decide`), transitive `unsafe`, project-local `@[implemented_by]` and `@[extern]` |
| **Spec & semantic cut** | `FAIL` | Collapsed `True` / `False` / constant-body project `def`s in statements; kernel-verified semantically vacuous premises (`∀ x, ¬P x`, unfolding non-recursive local defs); kernel-verified tautological goals (`Q` holds without explicit `Prop` premises); vacuous `False.elim` ignoring an explicit premise |
| **Dead premises** | `FAIL` / `WARN` | Explicit `Prop` hypotheses silenced via `_h`, `intro _`, `have _ := h`, dead `have` chains, or `simp_all`/`omega` (`FAIL`); unused `Prop` typeclasses (`WARN`, auto-fixable with `lean-cut weaken`); unused structure fields, including through `._proof_*` helpers (`WARN`) |
| **Proof shape** | `REPORT` | Kernel term blowup (`tree / DAG` + top shared `hotSubterm`), SCC cycles, proof rank, and load-bearing bottleneck lemmas |

## Quick start

Requires Python 3.10+ (zero third-party Python dependencies) and your existing Lean 4 / Lake toolchain:

```bash
git clone https://github.com/DanielSwift1992/lean-cut
cd lean-cut
pip install -e .
```

Audit any compiled Lean 4 project (`lake build` green):

```bash
lean-cut run --project /path/to/your-lean-repo MyRootModule \
  --cert cut-certificate.json \
  --markdown cut-report.md \
  --strict
```

Preview or apply transitive typeclass weakening to fixpoint:

```bash
lean-cut weaken --project /path/to/your-lean-repo MyRootModule          # dry-run
lean-cut weaken --project /path/to/your-lean-repo MyRootModule --apply  # fixpoint waves + lake build
```

Or run without installing via `PYTHONPATH=src python3 -m lean_cut ...`. `--strict` exits `1` on `FAIL` and `0` on `PASS` or `WARN`.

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

Publishes the Markdown summary to `GITHUB_STEP_SUMMARY` and writes `lean-cut-certificate.json`.

## Validation

Tested on Lean `v4.35.0` and `v4.36.0` across **4,000+ compiled theorems**:

- **Zero false positives on Lean's core libraries:** 0 unused explicit `Prop` flags across 804 theorems in Lean 4 Stdlib and Batteries (and 0 across proved tasks in UC Berkeley's Verina benchmark).
- **100% catch rate on adversarial controls (`tests/controls.lean`):** catches all 15 linter-bypass, spec-gaming, semantic vacuity, and tautology patterns while Lean's `linter.unusedVariables` stays silent, with 0 false positives across 5 clean controls (including genuine `→ False` negation theorems).
- **Fast on real codebases:** full 4-level kernel + semantic audit over 1,612 theorems and 2,037 definitions runs in ~8.2 seconds, with 0 semantic false positives.
- **Proven fixpoint weakening:** `lean-cut weaken` automatically resolves multi-wave transitive unused lawfulness typeclasses to exact fixpoint with full build verification and rollback protection.

## Honest limits

`lean-cut` is conservative by design: semantic checks only flag vacuity or tautology when Lean's own kernel accepts a synthesized proof within a tight per-theorem budget; eta-contracted proof terms stop binder pairing rather than guessing; and structures passed opaquely into unexpanded functions or `Eq.rec` are marked escaped rather than raising false alarms. It closes structural and semantic blind spots between `lake build` and review; it does not judge whether a formal statement matches an informal paper.

## Self-test

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## License

Apache-2.0
