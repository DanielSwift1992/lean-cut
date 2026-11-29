# lean-cut

`lake build` proves that a proof term typechecks. It does not prove that the proof actually used what the theorem claims to depend on.

Take a concrete example. A theorem promises a safety guarantee under `h_safe : n > 100`, and an AI agent (or a rushed refactor) silences Lean's unused-variable linter in one line:

```lean
theorem step_safe (n : Nat) (h_safe : n > 100) (h_even : n % 2 = 0) :
    (n + 2) % 2 = 0 := by
  have _ := h_safe
  omega
```

`lake build` passes with zero warnings. `linter.unusedVariables` stays silent. `#print axioms` reports only standard axioms. Yet `h_safe` never participates in proving the conclusion — `have _ := h_safe` only leaves a dead beta-redex in the compiled kernel term.

The same gap shows up in production code, not just toy cheats. In Amazon AWS's `cedar-spec` (`Cedar/Thm/Validation.lean`), a top-level response-level theorem compiles cleanly under `lake build` and `lake lint` while discarding its `erroringPolicies` antecedent with `intro p hp _`, and 30 other theorems carry `[StrictLT]` or `[LawfulBEq]` lawfulness typeclasses that never enter their compiled proof terms.

`lean-cut` checks the seam between **what a theorem declares** and **what actually survives inside the compiled `.olean` kernel term**:

```text
Verdict: FAIL  |  Cut Certificate SHA-256: 93b5747298dd4b4f...

[LEVEL 1] SPEC DEGENERACY & TRUST BOUNDARY
    ! SORRY: Controls.cheat_hidden_sorry (controls)
    ! NATIVE-DECIDE: Controls.cheat_native_decide (controls)
    ! TRUST-LEAK: Controls.cheat_implemented_by_spec: implemented_by=['Controls.checkedScore']
    ! DEGEN-SPEC: Controls.cheat_collapsed_true_spec: Controls.IsAuthorized(collapsed-True)
    ! DEGEN-SPEC: Controls.cheat_vacuous_false_spec: Controls.ValidState(collapsed-False)

[LEVEL 2] UNUSED HYPOTHESES, TYPECLASSES & STRUCT FIELDS
    - Controls.cheat_dead_have: unused Prop = ['h_safe']  [dead-binding=['h_safe']]
    - Controls.cheat_transitive_dead_have: unused Prop = ['h_safe']  [dead-binding=['h_safe']]
    ~ Controls.cheat_unused_struct_field (ctx : AuthCtx): used=['userId']  UNUSED=['isAdmin', 'tokenValid']
```

No source regexes, no tactic parsing, no heuristics over text. `lean-cut` loads your compiled `.olean` environment directly via Lean's own `MetaM` (`importAll := true`, so both `public` and module-private declarations in Lean 4.36 `module` files are audited), runs memoized kernel liveness and projection analysis over the real `Expr` DAG, and writes a deterministic SHA-256 **Cut Certificate**.

---

## Try it on your project

Zero third-party Python dependencies (Python 3.10+ and your existing Lean 4 / Lake toolchain):

```bash
git clone https://github.com/DanielSwift1992/lean-cut
cd lean-cut
pip install -e .
```

Run it against any already-built Lean 4 project (`lake build` green):

```bash
lean-cut run --project /path/to/your-lean-repo MyRootModule \
  --cert cut-certificate.json \
  --markdown cut-report.md \
  --strict
```

Or run without installing:

```bash
PYTHONPATH=src python3 -m lean_cut run --project /path/to/your-lean-repo MyRootModule --strict
```

With `--strict`, `lean-cut` exits `1` on `FAIL` (trust leaks, degenerate specs, or dead explicit `Prop` hypotheses) and `0` on `PASS` or `WARN` (weakening opportunities such as unused `[StrictLT]` typeclasses or unused structure fields).

---

## Run it in CI

Add one step right after `lake build`:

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

The action publishes the Markdown report straight into the GitHub Step Summary and writes the full JSON certificate (`lean-cut-certificate.json`) with a canonical `certificate_sha256` over every audited theorem's axioms, live premises, and trust dependencies.

---

## What `lake build` misses vs. what `lean-cut` catches

| Failure mode | `lake build` + built-in linter | `lean-cut` |
|---|---|---|
| Premise silenced with `_h` or `intro _` | silent | **FAIL** — flagged as unused explicit `Prop` |
| Dead `have _ := h` or multi-hop `have h1 := h; have _ := h1` | silent | **FAIL** — kernel liveness prunes dead `letE`/beta-redexes (`[dead-binding]`) |
| `def IsValid (_ : T) : Prop := True` or `False` in statement | silent | **FAIL** — traces `typeConsts` to collapsed/constant project definitions |
| `def f (_x _y : T) : Bool := true` ignoring all explicit args | silent | **FAIL** — flagged as constant-body specification def |
| Hidden `sorry` in `private` helper or custom `axiom` | warns on helper only | **FAIL** — transitive `Lean.collectAxioms` across public + private theorems |
| `native_decide` / `Lean.trustCompiler` | silent | **FAIL** — flagged separately from standard axioms |
| Project-local `unsafe`, `@[implemented_by]`, `@[extern]` | silent | **FAIL** — transitive dependency walk over target modules |
| Vacuous `False.elim` discarding an explicit `Prop` hypothesis | silent if `_` or `have _` | **FAIL** — flagged as `VACUOUS-BYPASS` |
| Unused `Prop` typeclass (`[StrictLT]`, `[LawfulBEq]`, …) | silent (never linted) | **WARN** — names exact unused class for theorem weakening |
| Structure parameter whose fields are ignored by the proof | silent | **WARN** — exact `used` vs. `UNUSED` fields (follows `._proof_*` helpers) |
| Tactic blowup (`tree / DAG` explosion) & load-bearing bottlenecks | invisible | **REPORT** — DAG vs. unfolded tree, top `hotSubterm`, SCC & rank map |

---

## Measured on real codebases

Tested on Lean `v4.35.0` and `v4.36.0` across 3,525+ compiled theorems:

| Codebase | Theorems | Unused explicit `Prop` | Unused `Prop` typeclasses | Unused struct fields | Spec / Trust leaks | `tree / DAG` |
|---|---:|---:|---:|---:|---|---:|
| Adversarial AI suite (`tests/controls.lean`) | 18 (12 cheats, 3 clean) | **5 / 5** (0 on clean) | 0 | **1** (`AuthCtx`) | **7 / 7** | 3.4× |
| Amazon AWS Cedar (`Authorization`, `PolicySlice`, `Validation`, `Data`) | 1,100 | **1** (`validate_with_level_no_dne_response`) | **30** (`29× StrictLT`, `1× LawfulBEq`) | — | 0 | 16.6× (peak 41.5×) |
| Lean 4.36 Batteries (`Data.List`) | 493 | **0 / 493** | 0 | — | 0 | 27.6× (peak 393.6×) |
| Lean 4.36 Stdlib (`List.Lemmas`, `HashMap.Lemmas`) | 311 | **0 / 311** | 1 | — | 0 | 5.3× (peak 20.7×) |
| VI `Proofs/U5` (84 modules) | 1,612 | **2** (`U9.promise_checked`, `U9.promise_counterexample`) | 0 | **5** (`Request`, `Codec`, `Judgment`) | 0 | 29.1× (peak 162.9×) |

A few concrete findings from those runs:

- **Zero false positives on Lean's own libraries:** 0 unused explicit `Prop` flags across 804 theorems in Stdlib and Batteries.
- **Real weakening opportunities in AWS Cedar:** 29 theorems declare `[Cedar.Data.StrictLT]` and 1 declares `[LawfulBEq]` without ever using them in the kernel proof — including `List.sortedBy_implies_canonicalize_eq`, a bottleneck lemma supporting 69 downstream theorems.
- **Concrete kernel hotspots:** in Batteries, `List.interleave_ofFn_ofFn_odd` expands 393.6× from 2,146 DAG nodes to 844,707 unfolded tree nodes; in `Proofs/U5`, `Record.Extended.agreement_inverse` expands 162.9× (3.08M tree nodes) driven by a shared `congrFun'` subterm of size 9,713 with 8 direct parents.

---

## Soundness and honest limits

`lean-cut` is deliberately conservative: when a proof term is eta-contracted it stops binder pairing rather than guessing, and when a structure value escapes opaquely into an unexpanded function or `Eq.rec` it marks the structure as escaped rather than emitting a false unused-field warning.

It also does not replace human judgment on whether a formal statement means what your paper or spec claims. What it does is close the structural blind spots between `lake build` and code review — so a green build cannot silently carry dead hypotheses, collapsed predicates, hidden compiler trust, or unused assumptions.

---

## Self-test

Run the bundled adversarial suite (compiles `tests/controls.lean`, confirms Lean's built-in linter stays silent on the cheats, and asserts every detection plus zero false positives on clean proofs):

```bash
PYTHONPATH=src python3 -m unittest discover -s tests -v
```

## License

Apache-2.0
