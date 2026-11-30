# lean-cut

**Verify what a Lean 4 proof actually used — not just that it typechecked.**

## The problem

When AI agents write Lean 4 proofs — or when humans refactor a large formalization — a green `lake build` only guarantees that a term matches its type. It does **not** guarantee that the proof depended on its stated assumptions, that its premises aren't secretly contradictory, that a live hypothesis isn't semantically redundant, or that a PR didn't quietly weaken a theorem statement or helper definition.

All of these pass `lake build`, `linter.unusedVariables`, and `#print axioms` with zero warnings:

```lean
-- 1. Dead premise silenced with `have _ := h_safe` (or `simp_all` / `bv_omega`)
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe; omega

-- 2. Hidden vacuous premise (not literally `False`, and `h` IS live in `omega`)
def ValidWindow (n : Nat) : Prop := n > 10 ∧ n < 5
theorem magic (n : Nat) (h : ValidWindow n) : n = 999 := by
  unfold ValidWindow at h; omega

-- 3. Live decorative premise (`h_fake` is genuinely used via `absurd`, yet redundant)
theorem sneaky (n : Nat) (h_real : n > 10) (h_fake : n % 2 = 0) : n > 5 := by
  by_cases hc : n % 2 = 0
  · omega
  · exact absurd h_fake hc

-- 4. Silent PR spec tampering: altering a theorem type or a helper `def` in its statement
```

Today, catching this gap means reading proof scripts and diffs by hand.

## The solution

`lean-cut` inspects **compiled `.olean` kernel terms** directly — no source regexes, no tactic parsing — through four tightly integrated commands:

1. **`lean-cut run` — Kernel liveness, projection & semantic cut audit:** loads compiled `.olean` terms via Lean's `MetaM` (`importAll := true`, covering Lean 4.36 `module` files), prunes dead `let`/`have` chains, checks trust-boundary escapes and unused struct fields, runs isolated kernel-verified (`Meta.check`) probes for **semantic vacuity** (`∀ x, ¬P x`), **tautological conclusions** (`Q` without `Prop` premises), and **per-premise semantic redundancy** (`Q` without `hᵢ`), and emits a deterministic SHA-256 **Cut Certificate**.
2. **`lean-cut diff` — PR anti-tampering & regression gate:** compares base and head Cut Certificates to block any new regressions on legacy codebases and detect silent **statement tampering** (α-invariant kernel `type_sha256` drift), **helper spec-def drift** (`def_sha256`), deleted theorems, and blowup regressions — while ignoring harmless binder renames.
3. **`lean-cut weaken` — Iterative fixpoint auto-weakener:** removes unused `Prop`-typed typeclass hypotheses across transitive waves, rebuilding each wave with automatic rollback on error until a fixpoint is reached.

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

## What it checks

| Scope | Gate | Catches |
|---|---|---|
| **Trust boundary** | `FAIL` | Transitive `sorryAx` (incl. `private` helpers), custom axioms, `native_decide` / `bv_decide` / `trustCompiler` (configurable via `--allow-bv-decide` / `--allow-native-decide`), transitive `unsafe`, project-local `@[implemented_by]` and `@[extern]` |
| **Spec & semantic cut** | `FAIL` | Collapsed `True` / `False` / constant-body project `def`s; kernel-verified vacuous premises (`∀ x, ¬P x`), tautological goals (`Q` without `Prop` premises), and live-yet-redundant single premises (`Q` without `hᵢ`); vacuous `False.elim` |
| **Dead premises** | `FAIL` / `WARN` | Explicit `Prop` hypotheses silenced via `_h`, `intro _`, `have _ := h`, dead `have` chains, or `simp_all`/`omega` (`FAIL`); unused `Prop` typeclasses (`WARN`, auto-fixable with `lean-cut weaken`); unused structure fields, including through `._proof_*` helpers (`WARN`) |
| **PR diff & shape** | `FAIL` / `REPORT` | `lean-cut diff`: α-invariant `STATEMENT-CHANGED`, `SPEC-DEF-CHANGED`, `THEOREM-REMOVED`, new regressions (`FAIL`), and `BLOWUP-REGRESSION`; plus `tree / DAG` blowup hotspots, SCC cycles, rank, and bottleneck lemmas |

## Quick start

Requires Python 3.10+ (zero third-party Python dependencies) and your existing Lean 4 / Lake toolchain:

```bash
git clone https://github.com/DanielSwift1992/lean-cut
cd lean-cut
pip install -e .
```

Audit a compiled Lean 4 project (`lake build` green):

```bash
lean-cut run --project /path/to/your-lean-repo MyRootModule \
  --cert cut-certificate.json \
  --markdown cut-report.md \
  --strict
```

Compare base and head certificates in a PR (blocks new regressions and silent statement/spec tampering):

```bash
lean-cut diff base-cert.json head-cert.json --markdown pr-diff.md --strict
```

Preview or apply transitive typeclass weakening to fixpoint:

```bash
lean-cut weaken --project /path/to/your-lean-repo MyRootModule          # dry-run
lean-cut weaken --project /path/to/your-lean-repo MyRootModule --apply  # fixpoint waves + lake build
```

Or run without installing via `PYTHONPATH=src python3 -m lean_cut ...`.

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
- **100% catch rate on adversarial controls (`tests/`):** catches all 16 linter-bypass, spec-gaming, semantic vacuity, tautology, and live-redundant-premise cheats while Lean's linter stays silent; catches silent statement tampering, helper spec-def drift, and theorem deletion while ignoring α-renaming; auto-weakens transitive 3-wave chains to exact fixpoint — with 0 false positives on clean controls.
- **Fast on real codebases:** full kernel + semantic + fingerprint audit over 1,612 theorems and 2,037 definitions runs in ~9.0 seconds with 0 semantic false positives.

## Honest limits

`lean-cut` is conservative by design: semantic checks only flag vacuity, tautology, or redundancy when Lean's own kernel accepts a synthesized proof within a tight per-theorem budget; eta-contracted proof terms stop binder pairing rather than guessing; and structures passed opaquely into unexpanded functions or `Eq.rec` are marked escaped rather than raising false alarms. It closes structural, semantic, and transition blind spots between `lake build` and review; it does not judge whether an initial formalization matches an informal paper.

## Self-test

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## License

Apache-2.0
