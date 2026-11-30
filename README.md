# lean-cut

**Native Lean 4 kernel-term auditor, execution-to-proof seam checker, PR diff gate, and typeclass weakener.**

`lean-cut` is a standalone Lean 4 Lake package with zero external dependencies and no Python runtime. It runs in two modes over the same engine:

1. **In-Lean seam root (`#lean_cut_seam` during `lake build`):** Declare `entries`, `claims`, `refusals`, and `premises` directly inside a Lean file. Lean's compiler checks every constant reference and refusal type match at elaboration time, then `lean-cut` audits the live `Environment` in-process with zero external config file.
2. **External CLI (`lean-cut audit`, `seam`, `diff`, `weaken`):** Inspect compiled `.olean` files for CI gates, cross-commit certificate diffs (`lean-cut diff`), automatic typeclass weakening, and auditing third-party repositories without modifying their source.

## What lean-cut catches

A Lean 4 proof can pass `lake build` with zero compiler warnings and zero `sorry` while proving much less than intended:

- Silenced or dead-bound hypotheses (`_h_safe : n > 100`, `have _ := h_safe`, or forwarding `h` into a helper that drops it).
- Contradictory premises (`ValidWindow n := n > 10 ∧ n < 5`) or tautological conclusions that hold without the declared `Prop` hypotheses.
- Semantically redundant hypotheses, including overlapping pairs where each premise is leave-one-out redundant but dropping both breaks the theorem.
- Collapsed specifications (`def IsAuthorized _ := True`, `def check _ _ := true`) or runtime overrides (`@[implemented_by]`, `@[extern]`, `unsafe`).
- Parametric or self-identity theorems (`evalFast x = evalFast x`, `evalFast x ≥ 0`, `(transform xs).length ≥ 0`, `x = y → evalFast x = evalFast y`, or conjunctive piggybacking `evalFast x = evalFast x ∧ otherSpec x`) that hold under replacing `evalFast` with any `f` of the same type.
- Weak specifications that accept a known wrong implementation (caught by `refusals` such as `coreStep := zeroStub`).
- Disconnected verification, where proofs cover a toy model while `main` executes a different unverified path.
- Silent statement or helper-definition tampering across commits, including multi-hop helper weakening and `def` to `opaque` downgrades.

## Build and install

`lean-cut` has zero external Lake dependencies and is tested on Lean `v4.35.0` and `v4.36.0`:

```bash
git clone https://github.com/DanielSwift1992/lean-cut.git
cd lean-cut
lake build
lake test
```

Add it as a Lake dependency in your `lakefile.toml` so both `#lean_cut_seam` and `lake exe lean-cut` match your project's exact Lean toolchain:

```toml
[[require]]
name = "lean-cut"
git = "https://github.com/DanielSwift1992/lean-cut"
rev = "v1.0.0"
```

## Quick start

### 1. In-Lean typed seam root (`#lean_cut_seam`)

For your own Lean 4 projects, place the seam root directly inside a module so names and refusal types are checked by Lean during `lake build`:

```lean
import LeanCut.Elab

#lean_cut_seam
  entries  := [MyApp.main]
  claims   := [MyApp.soundness, MyApp.coreStep_pos]
  refusals := [MyApp.coreStep := MyApp.zeroStub]
  premises := [MyApp.parseInput]
  strict_boundary := true
```

- Every identifier is resolved by Lean's elaborator (typos and renamed declarations fail compilation immediately).
- Every `TargetDef := BadStub` pair in `refusals` is checked for definitional type equality (`isDefEq`) during elaboration.
- Any audit failure, broken claim, bypassed refusal, or (under `strict_boundary := true`) uncovered def or inconclusive refusal fails the build.

### 2. Audit and Price Ledger (CLI)

```bash
lean-cut audit --project /path/to/your/lean-project --strict MyProject
```

Generates a deterministic SHA-256 Cut Certificate JSON (`--cert`) and Markdown report (`--markdown`) containing:

- **Price Ledger ("What stands if you drop X"):** For every axiom (`sorryAx`, custom axioms, `native_decide`, `bv_decide`, `Classical.choice`, `propext`, `Quot.sound`) and target runtime escape (`unsafe`, `@[implemented_by]`, `@[extern]`), reports how many theorems fall and how many stand without it.
- **Level 1 (Trust Boundary and Semantic Cut):** `sorryAx`, custom axioms, `native_decide` / `bv_decide`, `unsafe` / `@[implemented_by]` / `@[extern]` (traversing `@[implemented_by]` bodies inside target modules while excluding compiler-generated `<Inductive>.ctorIdx`), collapsed spec definitions, `Meta.check`-verified vacuous premises with minimal contradictory core (MUS), tautological goals, joint subset redundancy with minimal premise core and overlap detection, and syntactic self-identity goals (`e = e`, `e ↔ e`, `True`).
- **Level 2 (Binder Liveness, Typeclasses and Struct Fields):** Direct and multi-hop transitive dead `Prop` hypotheses (pruning dead `let` / `have` chains), unused `Prop` typeclass binders separated from `instance` search guards, and whole-graph transitive structure field projection audits across theorems and definitions.
- **Level 3 (Proof Term Size and Dependency Graph):** Deduplicated DAG vs. unfolded tree node counts with the highest-impact shared subterm, Tarjan SCC rings, bottom-up rank, and bottleneck lemmas by transitive dependents.

### 3. External seam manifest (`lean-cut.toml`)

When auditing external repositories without editing their `.lean` files, place a `lean-cut.toml` next to the project (or pass `--manifest`):

```toml
label = "MyApp"
modules = ["MyApp", "MyApp.Main"]
entries = ["MyApp.Main.main"]
claims = ["MyApp.soundness"]
refusals = ["MyApp.coreStep := MyApp.zeroStub"]
allowed_premises = ["MyApp.parseInput"]
strict_boundary = true
```

```bash
lean-cut seam --project /path/to/your/lean-project --strict --cert seam.json
```

Reachable executable definitions are classified as:

- `VERIFIED-BRIDGE`: Covered by at least one clean, non-parametric theorem with no unused or redundant explicit `Prop` premises and no trust leaks. When every covering theorem requires explicit `Prop` hypotheses (extracted from the theorem type even on eta-contracted proofs), `lean-cut` prints those acting premises (`[conditional: requires ...]`).
- `DECLARED-PREMISE`: Explicitly named in `allowed_premises` (or `premises` in `#lean_cut_seam`).
- `EXEC-TRUST-ESCAPE`: Reachable `unsafe`, `@[implemented_by]`, `@[extern]`, or `opaque` / `partial` definition with its shortest call path from the entrypoint.
- `UNCOVERED-EXEC`: Reachable definition with zero covering theorems and not declared in `allowed_premises` (compiler structure field getters and `Prop` predicates are excluded).
- `DISCONNECTED-SPEC`: Clean theorem about target executable definitions that are unreachable from the entrypoints.

**Replacement probes (`T -> forall f, T[d := f]` and `refusals`):**
- Before crediting a theorem `T` as covering an executable definition `d`, `lean-cut` replaces every occurrence of `d` in `T`'s statement with a fresh universally quantified variable `f : typeof d` and tests whether `Meta.check` accepts a proof of `T -> forall f, T[d := f]` (decomposing top-level `And` conjuncts). If provable, `T` is reported as `PARAMETRIC-SPEC` and cannot credit `d`.
- For each declared counterexample `TargetDef := BadStubDef` in `refusals`, `lean-cut` checks type compatibility (`isDefEq`) and probes both directions with `Meta.check`, returning one of four statuses:
  - `REFUTED`: `Meta.check` verified a proof of `¬ T[TargetDef := BadStubDef]` on at least one covering theorem (a concrete refusal witness).
  - `BYPASSED` (`FAIL`): `Meta.check` verified `T -> T[TargetDef := BadStubDef]` on all covering theorems.
  - `INVALID` (`FAIL`): `TargetDef` and `BadStubDef` do not have definitionally equal types or universe arity.
  - `INCONCLUSIVE` (`WARN`, or `FAIL` under `strict_boundary`): the bounded probe proved neither direction; a failed search is never treated as a refusal witness.

### 4. PR Regression Gate (`lean-cut diff`)

Compare Cut Certificates across commits to block regressions, statement tampering, and manifest weakening:

```bash
lean-cut diff --strict base-cert.json head-cert.json
```

Detects:
- `STATEMENT-CHANGED`: Full DAG-memoized SHA-256 fingerprint of the theorem type changed (invariant under binder and universe-parameter alpha-renaming, with no node truncation cap).
- `SPEC-DEF-CHANGED`: A theorem's statement did not change, but a target `def` or `opaque` transitively referenced by its statement changed or was converted from `def` to `opaque`.
- `THEOREM-REMOVED`: A theorem disappeared between base and head.
- `NEW-SORRY`, `NEW-CUSTOM-AXIOM`, `NEW-NATIVE-DECIDE`, `NEW-BV-DECIDE`, `NEW-TRUST-LEAK`, `NEW-DEGEN-SPEC`, `NEW-SEMANTIC-VACUOUS`, `NEW-TAUTOLOGY`, `NEW-REDUNDANT-PROP`, `NEW-UNUSED-PROP`, `NEW-TRANSITIVE-UNUSED-PROP`.
- `NEW-EXEC-TRUST-ESCAPE`, `NEW-PARAMETRIC-SPEC`, `CLAIM-BROKEN`, `CLAIM-REMOVED`, `REFUSAL-BYPASSED`, `REFUSAL-REMOVED`, `ENTRIES-CHANGED` (FAIL); `BOUNDARY-COVERAGE-DROP`, `REFUSAL-INCONCLUSIVE`, `BLOWUP-REGRESSION` (WARN).

### 5. Fixpoint Typeclass Weakener (`lean-cut weaken`)

Removes unused `Prop`-typed typeclass binders (both anonymous `[StrictLT α]` and named `[inst : LawfulMonad m]`) in transitive waves until fixed point, using Lean's `DeclarationRanges` for exact line ranges, skipping `instance` declarations (potential typeclass search guards), and rolling back automatically if a wave fails to rebuild:

```bash
lean-cut weaken --project /path/to/project --dry-run MyProject
lean-cut weaken --project /path/to/project --apply MyProject
```

## GitHub Actions

```yaml
- uses: DanielSwift1992/lean-cut@v1.0.0
  with:
    project: .
    modules: MyProject
    strict: "true"
```

When `lean-cut.toml` exists in `project` (or `manifest` / `entry` is provided), the action runs `lean-cut seam`, builds `lean-cut` against the project's `lean-toolchain`, writes the Cut Certificate JSON, and posts the Markdown report to `GITHUB_STEP_SUMMARY` even when the gate fails.

## What lean-cut establishes and what remains open

### Established directly

- **Exact readings of compiled `.olean` / `Environment` terms:** Axiom dependencies (`Lean.collectAxioms`), `Price Ledger` counts, live vs. dead explicit/implicit/transitive `Prop` binders, structure field projections, reachable call paths from `entries`, target `EXEC-TRUST-ESCAPE` leaks, and transitive `SPEC-DEF-CHANGED` / alpha-invariant `STATEMENT-CHANGED` diffs are read directly from compiled terms.
- **`Meta.check`-verified positive witnesses:** Every finding of `SEMANTIC-VACUOUS`, `TAUTOLOGY-GOAL`, `SEMANTIC-REDUNDANT`, `PARAMETRIC-SPEC`, `REFUSAL-BYPASSED`, and `REFUTED` is backed by a concrete Lean proof term checked by `Lean.Meta.check`.

### Obligations that remain open (checked by manifest, review, or separate proofs)

- **Premise nonemptiness and call-site transfer:** A clean audit without `SEMANTIC-VACUOUS` does not prove that a theorem's `Prop` hypotheses are satisfiable, nor that the caller at `entries` actually supplies them. When a `claim` or `VERIFIED-BRIDGE` carries explicit `Prop` hypotheses, `lean-cut` marks it `conditional` and prints those acting premises; discharging their nonemptiness (`∃ x, P x`) and call-site transfer remains a proof obligation. Implicit `{h : P}` and `Subtype` preconditions are not currently listed in `actingPremises`.
- **Specification strength and independent request:** Passing `T -> forall f, T[d := f]` only means `T` distinguishes `d` from at least one replacement `f`, not that `T` pins down every behavior of `d`. Choosing meaningful `refusals` and keeping a fixed base certificate for `lean-cut diff` (so code, claims, and manifest cannot be weakened together) remains the reviewer's obligation.
- **Outside the audited target modules:** External Lake dependencies (non-target packages), `IO` primitives, C/runtime code behind `@[extern]`, free prose outside Lean types, and the Lean compiler/kernel toolchain itself lie outside what `lean-cut` inspects.

### Current solver and scanner bounds (implementation limits)

- **Bounded semantic probes:** Probes use `rfl`, `assumption`, `contradiction`, `subst`, linear arithmetic (`omega`), closed `decide`, bounded `And` splitting (depth 4), and up to 16 concrete sample tuples for `REFUTED` witnesses within fixed heartbeat limits. Nonlinear arithmetic, recursive `BadStubDef` bodies, constrained inputs not hit by `{0, 1, 2}` / `[]` / `""` / `Inhabited.default`, and complex quantifier contradictions can return `INCONCLUSIVE` or miss a defect.
- **Premise and replacement windows:** Semantic premise redundancy runs on theorems with 2 to 6 live explicit `Prop` hypotheses (MUS vacuity core up to 8). Parametric `def` replacement checks one `def` at a time (not joint multi-def substitutions), expands non-recursive target `Prop` defs up to 256 DAG nodes, and skips `def`s instantiated at multiple distinct universe levels inside the same theorem (returning non-parametric conservatively).
- **Eta-contracted proofs:** Explicit `Prop` premises and semantic vacuity/tautology/redundancy probes read directly from `ti.type` even on eta-contracted proofs, while proof-body binder pairing (`auditBinders`) stops conservatively when no leading `.lam` is present.
- **Price Ledger measures current proofs:** Dropping an axiom (`Classical.choice`, `propext`, `Quot.sound`) reports how many current proof terms depend on it; a theorem that falls may still admit an alternative proof without that axiom.
- **Toolchain match:** Compiled `.olean` files are specific to the exact Lean 4 release; build `lean-cut` with the target project's Lean toolchain (automatic via `require` in `lakefile.toml`, `#lean_cut_seam`, or `action.yml`).

## License

Apache 2.0. See [LICENSE](LICENSE).
