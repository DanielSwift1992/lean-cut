# lean-cut

**Verify what a Lean 4 proof actually used — not just that it typechecked.**

## The problem

When AI agents generate Lean 4 proofs — or when humans refactor a large formalization — a green `lake build` is no longer enough. Lean's kernel checks that a proof term matches its type; it does **not** check that the proof actually depended on the assumptions in the signature or that the specification wasn't quietly hollowed out.

Three things pass `lake build`, `linter.unusedVariables`, and `#print axioms` with zero warnings:

```lean
-- 1. Linter-silenced dead premise (`have _ := h_safe` leaves a dead beta-redex)
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe
  omega

-- 2. Specification collapsed to True / False or a constant function
def IsAuthorized (_req : Nat) : Prop := True
theorem auth_ok (req : Nat) : IsAuthorized req := trivial

-- 3. Unnecessary assumptions that never enter the proof term (seen in production)
--    In AWS cedar-spec: 30 theorems carry unused [StrictLT]/[LawfulBEq],
--    and validate_with_level_no_dne_response discards erroringPolicies via `intro p hp _`.
```

Today, catching this gap means manually reading proof scripts and definitions line by line.

## The solution

`lean-cut` inspects the **compiled `.olean` kernel terms** directly — never source regexes or tactic text.

It loads your compiled environment through Lean's own `MetaM` (with `importAll := true`, covering both `public` and module-private declarations in Lean 4.36 `module` files), runs memoized kernel liveness analysis that prunes dead `let`/`have` chains, checks specification definitions and trust-boundary escapes, traces which fields of structure parameters actually enter the proof, and emits a deterministic SHA-256 **Cut Certificate** for CI.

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

## What it catches

| Scope | Gate | What `lean-cut` catches (missed by `lake build` / linter) |
|---|---|---|
| **Trust boundary** | `FAIL` | Transitive `sorryAx` (incl. `private` helpers), custom axioms, `native_decide` / `trustCompiler`, transitive `unsafe`, project-local `@[implemented_by]` and `@[extern]` |
| **Spec degeneracy** | `FAIL` | Theorem statements referencing project `def`s collapsed to `True`, `False`, or constant functions ignoring all explicit arguments; vacuous `False.elim` ignoring an explicit premise |
| **Dead premises** | `FAIL` / `WARN` | Explicit `Prop` hypotheses silenced via `_h`, `intro _`, `have _ := h`, or multi-hop dead `have` chains (`FAIL`); unused `Prop` typeclasses like `[StrictLT]`/`[LawfulBEq]` (`WARN`); unused fields of structure parameters, even through `omega`/`decide` `._proof_*` helpers (`WARN`) |
| **Proof shape** | `REPORT` | Kernel term blowup (`tree / DAG` ratio + top shared `hotSubterm`), Tarjan SCC cycles, proof rank, and load-bearing bottleneck lemmas ranked by downstream dependents |

## Quick start

Python 3.10+ (zero third-party Python dependencies) and your existing Lean 4 / Lake toolchain:

```bash
git clone https://github.com/DanielSwift1992/lean-cut
cd lean-cut
pip install -e .
```

Run on any already-built Lean 4 project:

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

Drop one step after `lake build`:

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

Publishes the Markdown summary directly to `GITHUB_STEP_SUMMARY` and writes `lean-cut-certificate.json`.

## Measured on real codebases

Tested on Lean `v4.35.0` and `v4.36.0` across 4,000+ compiled theorems:

| Codebase | Theorems | Unused explicit `Prop` | Unused `Prop` typeclasses | Unused struct fields | Spec / Trust leaks | `tree / DAG` |
|---|---:|---:|---:|---:|---|---:|
| Adversarial AI suite (`tests/controls.lean`) | 18 (12 cheats, 3 clean) | **5 / 5** (0 on clean) | 0 | **1** (`AuthCtx`) | **7 / 7** | 3.4× |
| Amazon AWS / Lean FRO `LNSym` (Armv8) | 486 | **9** (5 silenced by `simp_all` / `bv_omega`) | 0 | **1** (`ArmState`) | 68 `bv_decide`, 32 `@[implemented_by]` | **3,271×** (peak >23,660×) |
| Amazon AWS Cedar (`Authorization`, `PolicySlice`, `Validation`, `Data`) | 1,100 | **1** (`validate_with_level_no_dne_response`) | **30** (`29× StrictLT`, `1× LawfulBEq`) | — | 0 | 16.6× (peak 41.5×) |
| Lean 4.36 Batteries (`Data.List`) | 493 | **0 / 493** | 0 | — | 0 | 27.6× (peak 393.6×) |
| Lean 4.36 Stdlib (`List.Lemmas`, `HashMap.Lemmas`) | 311 | **0 / 311** | 1 | — | 0 | 5.3× (peak 20.7×) |
| UC Berkeley `Verina` (proved non-Mathlib tasks) | 25 | **0 / 25** | 0 | 0 | 0 | peak 71.5× |
| VI `Proofs/U5` (84 modules) | 1,612 | **2** (`U9.promise_checked`, `U9.promise_counterexample`) | 0 | **5** (`Request`, `Codec`, `Judgment`) | 0 | 29.1× (peak 162.9×) |

- **Zero false positives on Lean's core libraries:** 0 unused explicit `Prop` flags across 804 theorems in Stdlib and Batteries (and 0 across 25 proved UC Berkeley Verina tasks).
- **`simp_all` / `bv_omega` silently blind Lean's linter in AWS `LNSym`:** `entire_memory_subset_legal_regions_eq_addr` never uses `h1 : mem_subset ...`, `DPSFP.pc_of_exec_advanced_simd_three_same` never uses `h_no_err : read_err s' = None`, and `lt_or_gt_of_mem_separate_of_mem_legal_of_mem_legal` never uses `hb : mem_legal b1 b2` — all missed by `lake build` and `linter.unusedVariables` because `simp_all` touches every local hypothesis syntactically.
- **Concrete weakening wins in AWS Cedar:** 30 theorems carry unused `[StrictLT]` or `[LawfulBEq]` assumptions — including `List.sortedBy_implies_canonicalize_eq`, a bottleneck lemma supporting 69 downstream theorems.
- **Pinpointed blowup hotspots:** `popcount32_sym_meets_spec` in `LNSym` hits >1B unfolded tree nodes (>23,660× from 42,265 DAG nodes); `List.interleave_ofFn_ofFn_odd` in Batteries expands 393.6× (2,146 DAG → 844,707 tree nodes).

## Honest limits

`lean-cut` is conservative by design: it stops binder pairing on eta-contracted proof terms and marks a structure as escaped whenever it passes opaquely into an unexpanded function or `Eq.rec`, preferring silence over false alarms. It does not judge whether a formal statement matches an informal paper — it closes the structural blind spots between `lake build` and human review.

## Self-test

Compiles `tests/controls.lean`, verifies Lean's linter stays silent on the cheats, and asserts every detection with zero false positives on the clean controls:

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## License

Apache-2.0
