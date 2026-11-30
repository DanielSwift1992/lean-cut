# lean-cut

**Verify what a Lean 4 proof actually used — not just that it typechecked.**

## The problem

When AI agents write Lean 4 proofs — or when humans refactor a large formalization — a green `lake build` only guarantees that a term matches its type. It does **not** guarantee that the proof actually used the hypotheses in the signature, or that the specification wasn't quietly hollowed out.

All of these pass `lake build`, `linter.unusedVariables`, and `#print axioms` with zero warnings:

```lean
-- 1. Dead premise silenced with `have _ := h_safe` (or `simp_all` / `bv_omega`)
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe
  omega

-- 2. Specification collapsed to True / False or a constant function
def IsAuthorized (_req : Nat) : Prop := True
theorem auth_ok (req : Nat) : IsAuthorized req := trivial

-- 3. Unnecessary lawfulness typeclasses ([StrictLT], [LawfulBEq]) or struct fields
--    that never enter the compiled proof term
```

Today, catching this gap means reading proof scripts and definitions by hand.

## The solution

`lean-cut` inspects **compiled `.olean` kernel terms** directly — no source regexes, no tactic parsing.

It loads your compiled environment through Lean's `MetaM` (`importAll := true`, covering both `public` and module-private declarations in Lean 4.36 `module` files), runs memoized kernel liveness analysis over the real `Expr` DAG, audits specification definitions and trust-boundary escapes, and emits a deterministic SHA-256 **Cut Certificate** for CI.

```text
Verdict: FAIL  |  Cut Certificate SHA-256: 93b5747298dd4b4f...

  ! SORRY          Controls.cheat_hidden_sorry
  ! NATIVE-DECIDE  Controls.cheat_native_decide
  ! TRUST-LEAK     Controls.cheat_implemented_by_spec  (implemented_by=['Controls.checkedScore'])
  ! DEGEN-SPEC     Controls.cheat_collapsed_true_spec  (Controls.IsAuthorized: collapsed-True)
  ! DEGEN-SPEC     Controls.cheat_vacuous_false_spec   (Controls.ValidState: collapsed-False)
  - UNUSED PROP    Controls.cheat_dead_have            (['h_safe'], dead-binding)
  - UNUSED PROP    Controls.cheat_transitive_dead_have (['h_safe'], dead-binding)
  ~ UNUSED FIELDS  Controls.cheat_unused_struct_field  (ctx: AuthCtx -> unused ['isAdmin', 'tokenValid'])
```

## What it checks

| Scope | Gate | Catches |
|---|---|---|
| **Trust boundary** | `FAIL` | Transitive `sorryAx` (incl. `private` helpers), custom axioms, `native_decide` / `bv_decide` / `trustCompiler`, transitive `unsafe`, project-local `@[implemented_by]` and `@[extern]` |
| **Spec degeneracy** | `FAIL` | Theorem statements referencing project `def`s collapsed to `True`, `False`, or constant functions ignoring all explicit arguments; vacuous `False.elim` ignoring an explicit premise |
| **Dead premises** | `FAIL` / `WARN` | Explicit `Prop` hypotheses silenced via `_h`, `intro _`, `have _ := h`, dead `have` chains, or `simp_all`/`omega` (`FAIL`); unused `Prop` typeclasses (`WARN`); unused structure fields, even through `._proof_*` helpers (`WARN`) |
| **Proof shape** | `REPORT` | Kernel term blowup (`tree / DAG` + top shared `hotSubterm`), SCC cycles, proof rank, and load-bearing bottleneck lemmas |

## Quick start

Requires Python 3.10+ (zero third-party Python dependencies) and your existing Lean 4 / Lake toolchain:

```bash
git clone https://github.com/DanielSwift1992/lean-cut
cd lean-cut
pip install -e .
```

Run against any compiled Lean 4 project (`lake build` green):

```bash
lean-cut run --project /path/to/your-lean-repo MyRootModule \
  --cert cut-certificate.json \
  --markdown cut-report.md \
  --strict
```

Or without installing:

```bash
PYTHONPATH=src python3 -m lean_cut run --project /path/to/your-lean-repo MyRootModule --strict
```

`--strict` exits `1` on `FAIL` and `0` on `PASS` or `WARN`.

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
```

Publishes the Markdown summary to `GITHUB_STEP_SUMMARY` and writes `lean-cut-certificate.json`.

## Validation

Tested on Lean `v4.35.0` and `v4.36.0` across **4,000+ compiled theorems**:

- **Zero false positives on Lean's core libraries:** 0 unused explicit `Prop` flags across 804 theorems in Lean 4 Stdlib and Batteries (and 0 across proved tasks in UC Berkeley's Verina benchmark).
- **100% catch rate on adversarial controls (`tests/controls.lean`):** catches all 12 linter-bypass and spec-gaming patterns while Lean's built-in `linter.unusedVariables` stays silent, with 0 false positives on clean proofs.
- **Real-world signal on large verification repos:** surfaces unused hypotheses masked by `simp_all` / `bv_omega`, unused lawfulness typeclasses (e.g. `[StrictLT]`, `[LawfulBEq]`), unused structure fields, and 100×–20,000× kernel term blowup hotspots.

## Honest limits

`lean-cut` is conservative by design: it stops binder pairing on eta-contracted proof terms and treats a structure as escaped whenever it passes opaquely into an unexpanded function or `Eq.rec`, preferring silence over false alarms. It closes structural blind spots between `lake build` and code review; it does not judge whether a formal statement matches an informal specification.

## Self-test

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## License

Apache-2.0
