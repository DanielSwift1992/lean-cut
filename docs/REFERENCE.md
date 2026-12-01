# lean-cut Reference

Detailed reference for CLI commands, outputs, `lean-cut.toml`, seam/refusal classifications, `diff`, `weaken`, and implementation bounds.

When running from a clone of `lean-cut`, invoke `.lake/build/bin/lean-cut`. When added as a Lake dependency in your project's `lakefile.toml`, invoke `lake exe lean-cut`. Target modules must already be built (`lake build`) before running `audit`, `seam`, or `weaken`.

## `audit`: JSON details vs. Markdown summary

```bash
lake exe lean-cut audit --project /path/to/project --strict \
  --cert audit.json --markdown audit.md MyProject
```

- `--cert FILE` writes the full JSON audit report with 256-bit SHA-256 fingerprints and a top-level `certificateSha256` computed over the full canonical JSON report (including `defFingerprints` and `seam` when present).
- `--markdown FILE` writes a concise Markdown summary (suitable for `GITHUB_STEP_SUMMARY`), not the full per-node JSON detail.

What `audit` reports:

- **Dependency counts (Price Ledger) & Axiom Cut:** For each axiom (`sorryAx`, custom axioms, `native_decide`, `bv_decide`, `Classical.choice`, `propext`, `Quot.sound`) and target runtime escape (`unsafe`, `@[implemented_by]`, `@[extern]`), reports how many current proof terms depend on it and how many stand without it. **Axiom Cut** additionally partitions affected theorems into purely inherited uses vs. local axiom-introducing root theorems (counting downstream theorems fed by each root and flagging **phantom roots** where `SHORTCUT-PROOF` already verified an axiom-lighter proof). A theorem that falls may still admit an alternative proof without that axiom.
- **Trust and semantic probes:** `sorryAx`, custom axioms, `native_decide` / `bv_decide`, target runtime escapes (traversing `@[implemented_by]` bodies inside target modules while excluding compiler-generated `<Inductive>.ctorIdx`), collapsed spec definitions, syntactic self-identity goals (`e = e`, `e ↔ e`, `True`), and `Meta.check`-backed probes for vacuous premises (with a reduced contradictory premise set found by bounded probes), tautological goals, and redundant explicit `Prop` premises (with a reduced sufficient set and overlap detection).
- **Binders and structure fields:** Direct and transitive unused `Prop` hypotheses (pruning dead `let` / `have` chains), unused `Prop` typeclass binders separated from `instance` declarations, and transitive structure field projection checks across target theorems and definitions. Theorems that already depend on `sorryAx` are flagged at Level 1 (`sorryHits`) and excluded from secondary Level 2 unused-binder and structure-field warnings (treating their forwarded slots as live/escaped so callers forwarding into `sorry` helpers are not falsely flagged).
- **Proof term, shortcut proofs, and graph metrics:** Deduplicated DAG vs. unfolded tree node counts (tree counts saturate at `10^9`), highest-impact shared subterm, Tarjan SCC rings, bottom-up rank, bottleneck lemmas by transitive dependents, and `SHORTCUT-PROOF` (`WARN`): for non-`sorry`, non-instance, non-vacuous/non-tautological theorems with `dagNodes >= 40` or at least one axiom, probes `rfl`, `assumption`, bounded closed `decide` (recursively checking nested expressions and `Prop`-returning definitions up to depth 4, allowing at most 2 total `∀`/`∃` quantifiers strictly over tiny finite domains such as `Bool` or `Fin n` with `n <= 16`), and `omega` (when arithmetic symbols are present, preferring constructive `Decidable.byContradiction`) on the exact theorem type and universe parameters, verifying candidates with Lean's kernel (`Lean.addDecl` in an isolated state), rejecting any direct or transitive circular dependency on the theorem itself or any added axiom, and accepting only proofs that either strictly drop ≥ 1 axiom or compress DAG nodes by ≥ 4× (with original `dagNodes >= 40`).

## `seam` and `lean-cut.toml`

Place `lean-cut.toml` in the target project root (or pass `--manifest FILE`):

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
lake exe lean-cut seam --project /path/to/project --strict \
  --cert seam.json --markdown seam.md
```

### Reachable definition classifications

- `VERIFIED-BRIDGE`: Covered by at least one theorem with no issues detected by the implemented checks and no parametricity witness found. When every covering theorem carries logical preconditions (explicit `(h : P)`, non-typeclass implicit `{h : P}`, or `Subtype` domain constraints `(x : {v // P v})`, extracted directly from theorem types), `lean-cut` marks it `conditional` and prints premise labels (e.g. `h:GT.gt`, `{h:GT.gt}`, `x:Subtype(GT.gt)`) from a smallest-length covering set.
- `DECLARED-PREMISE`: A reachable trust escape explicitly acknowledged in `allowed_escapes`, or an uncovered reachable definition (with no unallowed trust escape) listed in `allowed_premises` (or `premises` in `#lean_cut_seam`).
- `EXEC-TRUST-ESCAPE`: Reachable `unsafe`, `@[implemented_by]`, `@[extern]`, `opaque`, or `partial` definition, with its shortest call path from `entries`.
- `UNCOVERED-EXEC`: Reachable definition with no covering theorems and not listed in `allowed_premises` (compiler structure field getters and `Prop` predicates are excluded).
- `DISCONNECTED-SPEC`: Clean theorem about target executable definitions that are unreachable from `entries`.

### Replacement and refusal probes

- **Parametricity probe:** Before crediting theorem `T` as covering executable definition `d`, `lean-cut` replaces `d` in `T`'s type with a fresh universally quantified `f : typeof d` and tests whether `Meta.check` accepts a proof of `T → ∀ f, T[d := f]` (splitting top-level `And` conjuncts). A successful probe flags `PARAMETRIC-SPEC` and blocks credit. An unsuccessful probe is inconclusive and does not prove specification strength.
- **Refusals (`TargetDef := BadStubDef`):** Checked over covering theorems for `TargetDef` (restricted to declared `claims` when any declared claim covers `TargetDef`, otherwise all covering theorems). Each refusal returns one of six statuses:
  - `REFUTED`: `Meta.check` accepted a proof of `¬ T[TargetDef := BadStubDef]` on at least one covering theorem.
  - `BYPASSED` (`FAIL`): `Meta.check` accepted `T → T[TargetDef := BadStubDef]` on all checked covering theorems.
  - `INVALID` (`FAIL`): malformed spec, or `TargetDef` and `BadStubDef` do not have definitionally equal types or universe arity.
  - `MISSING` (`FAIL`): `TargetDef` or `BadStubDef` could not be resolved in the audited target definitions.
  - `UNCOVERED` (`FAIL`): zero clean covering theorems exist for `TargetDef`.
  - `INCONCLUSIVE` (`WARN`, or `FAIL` under `strict_boundary`): the bounded probe proved neither direction; an unsuccessful search is never counted as `REFUTED`.
- **Auto-SW4 (automatic degenerate mutant probes):** For each monomorphic `VERIFIED-BRIDGE` executable definition (up to 24 per seam check), `lean-cut` automatically synthesizes type-safe degenerate stubs (`fun _ => 0`, `fun _ => 1`, `fun _ => false`, `fun _ => true`, `fun _ => ""`, `fun _ => none`, `fun _ => []`, `fun _ => #[]`, and alpha-invariant identity projections `arg#k (id)`), skipping any mutant already definitionally equal (`isDefEq`) to the real function. Each mutant is checked across the covering theorems using the same `Meta.check` contract as manual refusals: a mutant is reported as `SURVIVED` (`WARN`) only when `Meta.check` proves `T → T[d := mutant]` on every covering theorem and refutes it on none.

## `diff`: cross-commit report comparison

```bash
lake exe lean-cut diff --strict base-cert.json head-cert.json
```

Optional flags: `--allow-type-change`, `--allow-removed`, `--allow-bv-decide`, `--allow-native-decide`, `--markdown FILE`, `--json FILE`.

Detects:

- `SCHEMA-MISMATCH`: `base` and `head` use incompatible report schemas or fingerprint formats (e.g. comparing a `v4`–`v6` report with a `v7` report from `v1.3.0`); regenerate the base report with the same `lean-cut` version.
- `STATEMENT-CHANGED`: DAG-memoized 256-bit SHA-256 fingerprint of the theorem type changed (alpha-invariant over binder names and universe parameter names).
- `SPEC-DEF-CHANGED`: A theorem's statement did not change, but a target `def` transitively referenced by its statement changed, a `def` was converted to `opaque`, or a referenced `opaque` changed its type. Changes to an `opaque` body alone are not tracked (its fingerprint hashes the type plus `::<opaque>`).
- `THEOREM-REMOVED`: A theorem present in `base` is absent in `head`.
- Audit regressions (`FAIL`): `NEW-SORRY`, `NEW-CUSTOM-AXIOM`, `NEW-NATIVE-DECIDE`, `NEW-BV-DECIDE`, `NEW-TRUST-LEAK`, `NEW-DEGEN-SPEC`, `NEW-SEMANTIC-VACUOUS`, `NEW-TAUTOLOGY`, `NEW-REDUNDANT-PROP`, `NEW-UNUSED-PROP`, `NEW-TRANSITIVE-UNUSED-PROP`.
- Audit warnings (`WARN`): `NEW-SELF-IDENTITY`, `NEW-UNUSED-TYPECLASS`, `NEW-TRANSITIVE-TYPECLASS`, `NEW-UNUSED-STRUCT-FIELD`, `NEW-SHORTCUT-PROOF`, `BLOWUP-REGRESSION` (improvements include `FIXED-SHORTCUT-PROOF`).
- Seam regressions (`FAIL`) and warnings (`WARN`):
  - If `base` includes a `seam` section and `head` omits it: `SEAM-SECTION-REMOVED` (`FAIL`).
  - When both reports include a `seam` section: `NEW-EXEC-TRUST-ESCAPE`, `NEW-PARAMETRIC-SPEC`, `CLAIM-BROKEN`, `CLAIM-REMOVED`, `REFUSAL-BYPASSED` (backed by `Meta.check` `BYPASSED`), `REFUSAL-FAILED` (`INVALID`/`MISSING`/`UNCOVERED`), `REFUSAL-REMOVED`, `ENTRIES-CHANGED`, `STRICT-BOUNDARY-WEAKENED`, `NEW-ALLOWED-ESCAPE` (`FAIL`); `NEW-DISCONNECTED-SPEC`, `NEW-UNCOVERED-EXEC`, `NEW-ALLOWED-PREMISE`, `NEW-AUTO-MUTANT-SURVIVED`, `AUTO-SW4-SKIPPED`, `BOUNDARY-COVERAGE-DROP`, `REFUSAL-INCONCLUSIVE` (`WARN`; improvements include `FIXED-AUTO-MUTANT-SURVIVED` only when head explicitly `REFUTED` the mutant).
  - Note: changes to audit-level allow policies (such as `--allow-bv-decide` / `--allow-native-decide`) are not stored in `seam` and are governed by `diff` CLI flags.

## `weaken`: iterative typeclass binder removal

```bash
lake exe lean-cut weaken --project /path/to/project --dry-run MyProject
lake exe lean-cut weaken --project /path/to/project --apply MyProject
```

Attempts iterative removal of unused `Prop`-typed typeclass binders (anonymous `[StrictLT α]` and named `[inst : LawfulMonad m]`), up to 10 waves by default (`--max-waves N`), skipping `instance` declarations (which can act as typeclass search guards). Source edits locate binders with Lean's `DeclarationRanges` and a line-based text scanner with fallback, stopping a wave if no editable binder can be matched. After each wave under `--apply`, `lean-cut` rebuilds the selected modules and restores the current wave's source edits if rebuilding fails; it does not check downstream consumers outside the selected modules.

## Solver and scanner bounds

- **Bounded semantic probes:** Use `rfl`, `assumption`, `contradiction`, `subst`, `omega`, closed `decide`, bounded `And` splitting (depth 4), and concrete counterexample sampling (up to 16 tuples over up to 6 leading binders, drawn from small defaults such as `{0, 1, 2}`, `[]`, `""`, `Inhabited.default`) within fixed heartbeat limits.
- **Premise reduction and redundancy windows:** Vacuous-premise reduction runs greedy deletion when there are at most 8 eligible logical `Prop` hypotheses (explicit or non-typeclass implicit; not proved minimal). Redundancy probing requires at least 2 live logical `Prop` hypotheses and at most 6 eligible logical `Prop` hypotheses total (including already-unused ones).
- **Parametric replacement scope:** Checks one `def` at a time (not joint multi-def substitutions), unfolds non-recursive target `Prop` `def` bodies up to 256 DAG nodes per definition, and skips `def`s instantiated at multiple distinct universe levels within the same theorem.
- **Eta-contracted proofs:** Premise label extraction and semantic vacuity, tautology, and redundancy probes all read directly from theorem types (`ti.type`), whereas proof-body binder pairing (`auditBinders`, used for syntactic unused-binder checks) stops conservatively when leading `.lam` binders are absent.
