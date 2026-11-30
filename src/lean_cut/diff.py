#!/usr/bin/env python3
"""Cut Certificate diff engine (`lean-cut diff base.json head.json`).

Implements VI §12 transition integrity across commits / pull requests:
  - Blocks ANY new regression (sorry, custom axiom, native_decide, trust leak,
    degenerate spec, semantic vacuity/tautology/redundancy, unused explicit Prop)
    even on legacy codebases that cannot yet enable whole-repo --strict.
  - Detects silent statement tampering (alpha-invariant kernel `type_sha256` drift
    and helper specification `def_sha256` drift) and deleted theorems.
  - Surfaces kernel blowup regressions and celebrates cleaned-up findings.
"""
import json
from pathlib import Path

from lean_cut.auditor import display_name


def _names_from_list(items) -> set[str]:
    out = set()
    for x in items or []:
        if isinstance(x, str):
            out.add(x)
        elif isinstance(x, dict) and "theorem" in x:
            out.add(x["theorem"])
    return out


def compare_certificates(
    base_path: str,
    head_path: str,
    allow_type_change: bool = False,
    allow_removed: bool = False,
    allow_bv_decide: bool = False,
    blowup_factor: float = 5.0,
) -> dict:
    base = json.loads(Path(base_path).read_text(encoding="utf-8"))
    head = json.loads(Path(head_path).read_text(encoding="utf-8"))

    b1, h1 = base.get("level1_summary", {}), head.get("level1_summary", {})
    b2, h2 = base.get("level2_summary", {}), head.get("level2_summary", {})
    bfp, hfp = base.get("fingerprints", {}), head.get("fingerprints", {})

    b_thms = bfp.get("theorems", {})
    h_thms = hfp.get("theorems", {})
    b_defs = bfp.get("defs", {})
    h_defs = hfp.get("defs", {})

    regressions: list[tuple[str, str]] = []
    warnings: list[tuple[str, str]] = []
    improvements: list[tuple[str, str]] = []

    # 1. New Level 1 & Level 2 regressions
    fail_sets = [
        ("NEW-SORRY", _names_from_list(b1.get("sorry")), _names_from_list(h1.get("sorry"))),
        ("NEW-CUSTOM-AXIOM", _names_from_list(b1.get("custom_axioms")), _names_from_list(h1.get("custom_axioms"))),
        ("NEW-NATIVE-DECIDE", _names_from_list(b1.get("native_decide")), _names_from_list(h1.get("native_decide"))),
        ("NEW-TRUST-LEAK", _names_from_list(b1.get("trust_leaks")), _names_from_list(h1.get("trust_leaks"))),
        ("NEW-DEGEN-SPEC", _names_from_list(b1.get("degenerate_specs")), _names_from_list(h1.get("degenerate_specs"))),
        ("NEW-SEMANTIC-VACUOUS", _names_from_list(b1.get("semantic_vacuous")), _names_from_list(h1.get("semantic_vacuous"))),
        ("NEW-TAUTOLOGY", _names_from_list(b1.get("semantic_tautology")), _names_from_list(h1.get("semantic_tautology"))),
        ("NEW-REDUNDANT-PROP", _names_from_list(b1.get("semantic_redundant")), _names_from_list(h1.get("semantic_redundant"))),
        ("NEW-UNUSED-PROP", _names_from_list(b2.get("unused_explicit_prop")), _names_from_list(h2.get("unused_explicit_prop"))),
        ("NEW-TRANSITIVE-UNUSED-PROP", _names_from_list(b2.get("transitive_unused_explicit_prop")), _names_from_list(h2.get("transitive_unused_explicit_prop"))),
    ]
    if not allow_bv_decide:
        fail_sets.append(
            ("NEW-BV-DECIDE", _names_from_list(b1.get("bv_decide")), _names_from_list(h1.get("bv_decide")))
        )

    for tag, bs, hs in fail_sets:
        for t in sorted(hs - bs):
            regressions.append((tag, display_name(t)))

    # Improvements
    for tag, bs, hs in [
        ("FIXED-SORRY", _names_from_list(b1.get("sorry")), _names_from_list(h1.get("sorry"))),
        ("FIXED-UNUSED-PROP", _names_from_list(b2.get("unused_explicit_prop")), _names_from_list(h2.get("unused_explicit_prop"))),
        ("FIXED-TRANSITIVE-UNUSED-PROP", _names_from_list(b2.get("transitive_unused_explicit_prop")), _names_from_list(h2.get("transitive_unused_explicit_prop"))),
        ("FIXED-TYPECLASS", _names_from_list(b2.get("unused_implicit_prop")), _names_from_list(h2.get("unused_implicit_prop"))),
        ("FIXED-TRANSITIVE-TYPECLASS", _names_from_list(b2.get("transitive_unused_implicit_prop")), _names_from_list(h2.get("transitive_unused_implicit_prop"))),
    ]:
        for t in sorted(bs - hs):
            improvements.append((tag, display_name(t)))

    # New Level 1/2 warnings
    for tag, bs, hs in [
        ("NEW-SELF-IDENTITY", _names_from_list(b1.get("self_identity_goals")), _names_from_list(h1.get("self_identity_goals"))),
        ("NEW-UNUSED-TYPECLASS", _names_from_list(b2.get("unused_implicit_prop")), _names_from_list(h2.get("unused_implicit_prop"))),
        ("NEW-TRANSITIVE-TYPECLASS", _names_from_list(b2.get("transitive_unused_implicit_prop")), _names_from_list(h2.get("transitive_unused_implicit_prop"))),
        ("NEW-UNUSED-STRUCT-FIELD", _names_from_list(b2.get("unused_struct_fields")), _names_from_list(h2.get("unused_struct_fields"))),
    ]:
        for t in sorted(hs - bs):
            warnings.append((tag, display_name(t)))

    # Execution-to-proof boundary regressions (when both certificates include `boundary`)
    bb = base.get("boundary")
    hb = head.get("boundary")
    if isinstance(bb, dict) and isinstance(hb, dict):
        b_esc = {x["def"] for x in bb.get("trust_escapes", [])}
        h_esc = {x["def"] for x in hb.get("trust_escapes", [])}
        for dname in sorted(h_esc - b_esc):
            regressions.append(("NEW-EXEC-TRUST-ESCAPE", display_name(dname)))
        for dname in sorted(b_esc - h_esc):
            improvements.append(("FIXED-EXEC-TRUST-ESCAPE", display_name(dname)))

        b_disc = {x["theorem"] for x in bb.get("disconnected_specs", [])}
        h_disc = {x["theorem"] for x in hb.get("disconnected_specs", [])}
        for tname in sorted(h_disc - b_disc):
            warnings.append(("NEW-DISCONNECTED-SPEC", display_name(tname)))
        for tname in sorted(b_disc - h_disc):
            improvements.append(("FIXED-DISCONNECTED-SPEC", display_name(tname)))

        b_cov = bb.get("counts", {}).get("coverage_pct", 0.0)
        h_cov = hb.get("counts", {}).get("coverage_pct", 0.0)
        if h_cov + 0.1 < b_cov:
            warnings.append(("BOUNDARY-COVERAGE-DROP", f"{b_cov:.1f}% -> {h_cov:.1f}%"))

    # 2. Statement tampering, spec-def drift, removed theorems, and blowup regressions
    removed_thms = sorted(set(b_thms.keys()) - set(h_thms.keys()))
    added_thms = sorted(set(h_thms.keys()) - set(b_thms.keys()))
    changed_defs = {d for d in (set(b_defs.keys()) & set(h_defs.keys())) if b_defs[d] != h_defs[d]}

    for t in removed_thms:
        target = warnings if allow_removed else regressions
        target.append(("THEOREM-REMOVED", display_name(t)))

    for t in sorted(set(b_thms.keys()) & set(h_thms.keys())):
        bt = b_thms[t]
        ht = h_thms[t]
        if bt.get("type_sha256") and ht.get("type_sha256") and bt["type_sha256"] != ht["type_sha256"]:
            target = warnings if allow_type_change else regressions
            target.append(
                ("STATEMENT-CHANGED", f"{display_name(t)} ({bt['type_sha256'][:8]} -> {ht['type_sha256'][:8]})")
            )
        else:
            # Statement itself unchanged — check if any project `def` referenced in its statement changed!
            touched_spec_defs = sorted(d for d in ht.get("spec_defs", []) if d in changed_defs)
            if touched_spec_defs:
                target = warnings if allow_type_change else regressions
                target.append(
                    ("SPEC-DEF-CHANGED", f"{display_name(t)} (defs changed: {[display_name(d) for d in touched_spec_defs]})")
                )

        # Blowup regression check
        b_rat = bt.get("tree_nodes", 0) / max(1, bt.get("dag_nodes", 1))
        h_rat = ht.get("tree_nodes", 0) / max(1, ht.get("dag_nodes", 1))
        if ht.get("tree_nodes", 0) >= 5000 and b_rat > 0 and (h_rat / b_rat) >= blowup_factor:
            warnings.append(
                ("BLOWUP-REGRESSION", f"{display_name(t)} ({b_rat:.1f}x -> {h_rat:.1f}x, tree={ht['tree_nodes']:,})")
            )

    verdict = "FAIL" if regressions else ("WARN" if warnings else "PASS")
    return {
        "verdict": verdict,
        "base_label": base.get("label", base_path),
        "head_label": head.get("label", head_path),
        "base_sha256": base.get("certificate_sha256", ""),
        "head_sha256": head.get("certificate_sha256", ""),
        "added_theorems": [display_name(t) for t in added_thms],
        "removed_theorems": [display_name(t) for t in removed_thms],
        "regressions": regressions,
        "warnings": warnings,
        "improvements": improvements,
    }


def print_diff_report(d: dict) -> None:
    print(f"\n{'=' * 78}")
    print(f"LEAN-CUT DIFF: {d['base_label']}  ->  {d['head_label']}")
    print(f"{'=' * 78}")
    print(
        f"Verdict: {d['verdict']}  |  Added theorems: {len(d['added_theorems'])}  |  Removed: {len(d['removed_theorems'])}"
    )
    print(
        f"Base SHA-256: {d['base_sha256'][:16]}...  |  Head SHA-256: {d['head_sha256'][:16]}..."
    )
    if d["regressions"]:
        print(f"\n[REGRESSIONS — {len(d['regressions'])}]")
        for tag, detail in d["regressions"]:
            print(f"  ! {tag:22s} {detail}")
    if d["warnings"]:
        print(f"\n[WARNINGS — {len(d['warnings'])}]")
        for tag, detail in d["warnings"]:
            print(f"  ~ {tag:22s} {detail}")
    if d["improvements"]:
        print(f"\n[IMPROVEMENTS — {len(d['improvements'])}]")
        for tag, detail in d["improvements"]:
            print(f"  + {tag:22s} {detail}")
    if not d["regressions"] and not d["warnings"]:
        print("\nClean transition: zero regressions and zero statement tampering detected.")


def build_diff_markdown(d: dict) -> str:
    lines = [
        f"# lean-cut Diff: {d['base_label']} -> {d['head_label']}",
        "",
        f"- **Verdict:** `{d['verdict']}`",
        f"- **Theorems:** +{len(d['added_theorems'])} added, -{len(d['removed_theorems'])} removed",
        f"- **Base SHA-256:** `{d['base_sha256'][:16]}...` -> **Head SHA-256:** `{d['head_sha256'][:16]}...`",
        "",
    ]
    if d["regressions"]:
        lines.append("## Regressions")
        for tag, detail in d["regressions"]:
            lines.append(f"- `{tag}`: `{detail}`")
        lines.append("")
    if d["warnings"]:
        lines.append("## Warnings")
        for tag, detail in d["warnings"]:
            lines.append(f"- `{tag}`: `{detail}`")
        lines.append("")
    if d["improvements"]:
        lines.append("## Improvements")
        for tag, detail in d["improvements"]:
            lines.append(f"- `{tag}`: `{detail}`")
        lines.append("")
    return "\n".join(lines)
