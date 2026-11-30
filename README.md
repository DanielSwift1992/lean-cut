# lean-cut

**Native Lean 4 kernel-term auditor, execution-to-proof seam checker, PR diff gate, and typeclass weakener.**

`lean-cut` is a standalone Lean 4 Lake package with zero external dependencies and no Python runtime. It imports compiled `.olean` kernel terms directly and answers three questions about a Lean 4 codebase:

1. **Audit and Price Ledger (`lean-cut audit`):** What does each theorem actually rest on, which premises are vacuous, redundant, or dead across the call graph, and which theorems stand or fall if you drop each axiom or runtime escape?
2. **Execution-to-Proof Seam (`lean-cut seam` + `lean-cut.toml`):** Starting from your executable entrypoints (such as `main`), which reachable definitions are covered by genuine, non-parametric theorems, which escape into `unsafe` / `@[implemented_by]` / `@[extern]` / `opaque`, and which remain named unverified premises?
3. **Transitions (`lean-cut diff` and `lean-cut weaken`):** Did a commit tamper with theorem statements, weaken helper spec definitions, or drop seam coverage? And which unused `Prop` typeclass binders can be removed across transitive waves?

## Why kernel-term auditing

A Lean 4 proof can pass typechecking with zero compiler warnings and zero `sorry` while still proving something much weaker than intended:

- Silenced or dead-bound hypotheses (`_h_safe : n > 100`, `have _ := h_safe`, or forwarding `h` into a helper that drops it).
- Contradictory premises (`ValidWindow n := n > 10 ∧ n < 5`) or tautological conclusions that hold without the declared `Prop` hypotheses.
- Semantically redundant hypotheses, including overlapping pairs where each premise is leave-one-out redundant but dropping both breaks the theorem.
- Collapsed specifications (`def IsAuthorized _ := True`, `def check _ _ := true`) or runtime overrides (`@[implemented_by]`, `@[extern]`, `unsafe`).
- Parametric or self-identity theorems (`evalFast x = evalFast x`, `evalFast x ≥ 0`, `(transform xs).length ≥ 0`, `x = y → evalFast x = evalFast y`) that hold for any function `f` of the same type and say nothing about the implementation of `evalFast`.
- Disconnected verification, where proofs cover a toy model while `main` executes a different unverified path.

## Build and install

`lean-cut` builds in a few seconds with any Lean 4.35 or 4.36 toolchain (zero dependencies):

```bash
git clone https://github.com/DanielSwift1992/lean-cut.git
cd lean-cut
lake build
lake test
```

You can also add it directly as a Lake dependency in your `lakefile.toml` so `lake exe lean-cut` always matches your project's exact Lean toolchain:

```toml
[[require]]
name = "lean-cut"
git = "https://github.com/DanielSwift1992/lean-cut"
rev = "v1.0.0"
```

## Quick start

### 1. Audit and Price Ledger

```bash
lean-cut audit --project /path/to/your/lean-project --strict MyProject
```

Generates a deterministic SHA-256 Cut Certificate JSON (`--cert`) and Markdown report (`--markdown`) containing:

- **Price Ledger ("What stands if you drop X"):** For every axiom (`sorryAx`, custom axioms, `native_decide`, `bv_decide`, `Classical.choice`, `propext`, `Quot.sound`) and runtime escape (`unsafe`, `@[implemented_by]`, `@[extern]`), reports how many theorems fall and how many stand without it.
- **Level 1 (Trust Boundary and Semantic Cut):** `sorryAx`, custom axioms, `native_decide` / `bv_decide`, `unsafe` / `@[implemented_by]` / `@[extern]` (excluding compiler-generated `<Inductive>.ctorIdx`), collapsed spec definitions, kernel-verified vacuous premises with minimal contradictory core (MUS), tautological goals, joint subset redundancy with minimal premise core and overlap detection, and syntactic self-identity goals (`e = e`, `e ↔ e`, `True`).
- **Level 2 (Whole-Graph Binder and Field Liveness):** Direct and multi-hop transitive dead `Prop` hypotheses (pruning dead `let` / `have` chains), unused `Prop` typeclass binders separated from `instance` search guards, and whole-graph transitive structure field projection audits across both theorems and definitions.
- **Level 3 (Kernel Size and Cut Skeleton):** Deduplicated DAG vs. unfolded tree node counts with the highest-impact shared subterm, Tarjan SCC rings, bottom-up rank, and bottleneck lemmas by transitive dependents.

### 2. Execution-to-Proof Seam (`lean-cut.toml`)

Create a `lean-cut.toml` at your project root to declare the publication root, entrypoints, headline claims, and explicitly accepted premises:

```toml
label = "MyApp"
modules = ["MyApp", "MyApp.Main"]
entries = ["MyApp.Main.main"]
claims = ["MyApp.soundness"]
allowed_premises = ["MyApp.parseInput"]
strict_boundary = true
```

Run the seam check:

```bash
lean-cut seam --project /path/to/your/lean-project --strict --cert seam.json
```

For every reachable executable definition, `lean-cut seam` classifies it as:

- `VERIFIED-BRIDGE`: Covered by at least one clean, **non-parametric** theorem.
- `DECLARED-PREMISE`: Explicitly named in `allowed_premises` of `lean-cut.toml`.
- `EXEC-TRUST-ESCAPE`: Reachable `unsafe`, `@[implemented_by]`, `@[extern]`, or `opaque` / `partial` definition with its shortest call path from the entrypoint.
- `UNCOVERED-EXEC`: Reachable definition with zero covering theorems and not declared in `allowed_premises` (compiler structure field getters are excluded).
- `DISCONNECTED-SPEC`: Clean theorem about target executable definitions that are unreachable from the entrypoints.

**Kernel-verified parametric replacement test (`∀ f, T[d := f]`):** Before crediting a theorem `T` as covering an executable definition `d`, `lean-cut` replaces every occurrence of `d` in `T`'s statement with a fresh universally quantified variable `f : typeof d` and tests whether Lean's kernel proves `∀ f, T[d := f]` without `d`'s body. If provable, `T` is reported as `PARAMETRIC-SPEC` and cannot credit `d` as verified.

### 3. PR Regression Gate (`lean-cut diff`)

Compare Cut Certificates across commits to block silent regressions and statement tampering without requiring the entire repository to pass `--strict`:

```bash
lean-cut diff --strict base-cert.json head-cert.json
```

Detects:
- `STATEMENT-CHANGED`: Alpha-invariant kernel type fingerprint changed (renaming bound variables produces zero diff; changing any proposition or predicate fails).
- `SPEC-DEF-CHANGED`: A theorem's statement did not change, but a target `def` referenced in its statement did.
- `THEOREM-REMOVED`: A theorem disappeared between base and head.
- `NEW-SORRY`, `NEW-CUSTOM-AXIOM`, `NEW-NATIVE-DECIDE`, `NEW-BV-DECIDE`, `NEW-TRUST-LEAK`, `NEW-DEGEN-SPEC`, `NEW-SEMANTIC-VACUOUS`, `NEW-TAUTOLOGY`, `NEW-REDUNDANT-PROP`, `NEW-UNUSED-PROP`, `NEW-TRANSITIVE-UNUSED-PROP`.
- `NEW-EXEC-TRUST-ESCAPE`, `NEW-PARAMETRIC-SPEC`, `CLAIM-BROKEN`, `BOUNDARY-COVERAGE-DROP` (when seam reports are present).
- `BLOWUP-REGRESSION`: Kernel tree/DAG blowup grew by 5x or more.

### 4. Fixpoint Typeclass Weakener (`lean-cut weaken`)

Removes unused `Prop`-typed typeclass binders (such as `[StrictLT α]` or `[LawfulMonad m]`) in transitive waves until fixed point, using Lean's kernel `DeclarationRanges` for exact source locations, skipping `instance` declarations (potential typeclass search guards), and rolling back automatically if any wave fails to rebuild:

```bash
# Preview wave-1 and predicted transitive cascade candidates without editing files
lean-cut weaken --project /path/to/project --dry-run MyProject

# Apply wave by wave, rebuilding and verifying with Lake at each step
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

When `lean-cut.toml` exists in `project` (or `manifest` / `entry` is provided), the action automatically runs `lean-cut seam`, builds `lean-cut` against the project's own `lean-toolchain`, writes the Cut Certificate JSON, and posts the Markdown report to `GITHUB_STEP_SUMMARY` even when the gate fails.

## License

Apache 2.0. See [LICENSE](LICENSE).
