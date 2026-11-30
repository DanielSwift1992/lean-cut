#!/usr/bin/env python3
"""Execution-to-Proof Boundary Cut (`lean-cut boundary` / `--entry`).

Connects the executable call graph rooted at one or more entrypoint definitions
(e.g. `main` or public API functions) to the project's clean verified theorems:
- `VERIFIED-BRIDGE`: reachable executable defs referenced by clean theorem statements
- `EXEC-TRUST-ESCAPE`: reachable defs with `unsafe`, `@[implemented_by]`, `@[extern]`, or `opaque`/`partial`
- `UNCOVERED-EXEC`: reachable defs with zero clean theorems referencing them (named unverified premises)
- `DISCONNECTED-SPEC`: clean theorems about target executable defs unreachable from the entrypoint(s)
"""
from collections import defaultdict, deque

from lean_cut.auditor import display_name


def _resolve_entries(defs_by_name: dict[str, dict], requested: list[str] | None) -> tuple[list[str], list[str]]:
    """Resolve user-supplied entry names (exact or suffix match) or auto-detect `main`."""
    all_names = sorted(defs_by_name.keys())
    if not requested:
        auto = [n for n in all_names if n == "main" or n.endswith(".main")]
        return auto, []

    resolved: list[str] = []
    missing: list[str] = []
    for req in requested:
        if req in defs_by_name:
            resolved.append(req)
            continue
        suffix_matches = [n for n in all_names if n.endswith("." + req)]
        if len(suffix_matches) == 1:
            resolved.append(suffix_matches[0])
        elif len(suffix_matches) > 1:
            resolved.extend(suffix_matches)
        else:
            missing.append(req)
    return list(dict.fromkeys(resolved)), missing


def analyze_boundary(
    res: dict,
    entries: list[str] | None = None,
    strict_boundary: bool = False,
) -> dict:
    raw_defs = res.get("raw_defs", [])
    thms = res.get("level3", {}).get("thms", [])
    l1 = res.get("level1", {})

    defs_by_name = {d["name"]: d for d in raw_defs}
    prop_def_names = {d["name"] for d in raw_defs if d.get("isPropDef")}
    proj_fn_names = {d["name"] for d in raw_defs if d.get("isProjFn")}
    exec_def_names = {d["name"] for d in raw_defs if not d.get("isPropDef") and not d.get("isProjFn")}

    resolved_entries, missing_entries = _resolve_entries(defs_by_name, entries)

    # 1. BFS reachable executable defs from resolved entrypoints, recording shortest witness path
    shortest_path: dict[str, list[str]] = {}
    q: deque[str] = deque()
    for e in resolved_entries:
        shortest_path[e] = [e]
        q.append(e)

    while q:
        cur = q.popleft()
        d = defs_by_name.get(cur)
        if not d:
            continue
        for nxt in d.get("defConsts", []):
            if nxt in defs_by_name and nxt not in shortest_path:
                shortest_path[nxt] = shortest_path[cur] + [nxt]
                q.append(nxt)

    reachable = [n for n in sorted(shortest_path.keys()) if n in exec_def_names]
    reachable_proj_count = sum(1 for n in shortest_path.keys() if n in proj_fn_names)
    reachable_set = set(reachable)

    # 2. Identify non-trivial clean theorems (no Level 1 failure AND not a syntactic self-identity e = e / True)
    bad_l1 = (
        {r["name"] for r in l1.get("sorry_hits", [])}
        | {r["name"] for _, r in l1.get("custom_ax_hits", [])}
        | {r["name"] for _, r in l1.get("spec_degen_hits", [])}
        | {r["name"] for r in l1.get("semantic_vacuous_hits", [])}
        | {r["name"] for r in l1.get("semantic_tautology_hits", [])}
        | {r["name"] for r in thms if r.get("isSelfIdentityGoal")}
    )
    clean_thms = [r for r in thms if r["name"] not in bad_l1]

    # Expand Prop spec-defs so `theorem ok : ValidSpec x` credits executable defs inside `ValidSpec`
    prop_def_closure: dict[str, set[str]] = {}
    for pname in prop_def_names:
        seen_p: set[str] = set()
        exec_refs: set[str] = set()
        pq = deque([pname])
        while pq:
            c = pq.popleft()
            if c in seen_p:
                continue
            seen_p.add(c)
            cd = defs_by_name.get(c)
            if not cd:
                continue
            for nxt in cd.get("defConsts", []):
                if nxt in exec_def_names:
                    exec_refs.add(nxt)
                elif nxt in prop_def_names and nxt not in seen_p:
                    pq.append(nxt)
        prop_def_closure[pname] = exec_refs

    def_to_theorems: dict[str, list[str]] = defaultdict(list)
    thm_exec_targets: dict[str, set[str]] = {}

    for r in clean_thms:
        tname = r["name"]
        covered: set[str] = set()
        for c in r.get("typeConsts", []):
            if c in exec_def_names:
                covered.add(c)
            elif c in prop_def_closure:
                covered.update(prop_def_closure[c])
        thm_exec_targets[tname] = covered
        for dname in covered:
            def_to_theorems[dname].append(tname)

    # 3. Classify every reachable executable def
    trust_escapes = []
    verified_defs = []
    uncovered_defs = []

    for dname in reachable:
        d = defs_by_name[dname]
        escape_reasons = []
        if d.get("isUnsafe"):
            escape_reasons.append("unsafe")
        if d.get("hasImplementedBy"):
            escape_reasons.append("@[implemented_by]")
        if d.get("hasExtern"):
            escape_reasons.append("@[extern]")
        if d.get("isOpaque"):
            escape_reasons.append("opaque/partial")

        path_disp = [display_name(x) for x in shortest_path[dname]]
        thms_for_d = sorted(def_to_theorems.get(dname, []))

        if escape_reasons:
            trust_escapes.append(
                {
                    "def": dname,
                    "module": d["module"],
                    "reasons": escape_reasons,
                    "call_path": path_disp,
                    "theorems": thms_for_d[:5],
                }
            )
        elif thms_for_d:
            verified_defs.append(
                {
                    "def": dname,
                    "module": d["module"],
                    "theorem_count": len(thms_for_d),
                    "sample_theorems": thms_for_d[:5],
                    "call_path": path_disp,
                }
            )
        else:
            uncovered_defs.append(
                {
                    "def": dname,
                    "module": d["module"],
                    "call_path": path_disp,
                }
            )

    # 4. Disconnected specs: clean non-private, non-instance theorems about target exec defs
    #    NONE of which are reachable from the execution entrypoint(s)
    disconnected_specs = []
    if resolved_entries:
        for r in clean_thms:
            tname = r["name"]
            if r.get("isInstance") or tname.startswith("_private."):
                continue
            exec_refs = thm_exec_targets.get(tname, set())
            if exec_refs and not (exec_refs & reachable_set):
                disconnected_specs.append(
                    {
                        "theorem": tname,
                        "module": r["module"],
                        "unreachable_defs": sorted(exec_refs),
                    }
                )

    coverage_ratio = len(verified_defs) / max(1, len(reachable)) if reachable else 0.0

    fail_reasons = []
    warn_reasons = []
    if missing_entries:
        fail_reasons.append(f"entrypoint(s) not found: {missing_entries}")
    if not resolved_entries:
        fail_reasons.append("no execution entrypoints found (pass --entry <DefName>)")
    if trust_escapes:
        fail_reasons.append(f"{len(trust_escapes)} reachable trust escape(s) (unsafe/@[implemented_by]/@[extern]/opaque)")
    if resolved_entries and reachable and not verified_defs and clean_thms:
        fail_reasons.append("0 reachable executable defs are referenced by any clean theorem (total spec/exec disconnect)")
    if disconnected_specs:
        msg = f"{len(disconnected_specs)} theorem(s) target executable defs unreachable from entrypoint(s)"
        (fail_reasons if strict_boundary else warn_reasons).append(msg)
    if uncovered_defs:
        msg = f"{len(uncovered_defs)} reachable executable def(s) have 0 covering theorems (named unverified premises)"
        (fail_reasons if strict_boundary else warn_reasons).append(msg)

    verdict = "FAIL" if fail_reasons else ("WARN" if warn_reasons else "PASS")

    return {
        "verdict": verdict,
        "entries": resolved_entries,
        "missing_entries": missing_entries,
        "fail_reasons": fail_reasons,
        "warn_reasons": warn_reasons,
        "counts": {
            "reachable_exec_defs": len(reachable),
            "skipped_proj_fns": reachable_proj_count,
            "verified_defs": len(verified_defs),
            "trust_escapes": len(trust_escapes),
            "uncovered_defs": len(uncovered_defs),
            "disconnected_specs": len(disconnected_specs),
            "coverage_pct": round(coverage_ratio * 100.0, 1),
        },
        "trust_escapes": trust_escapes,
        "verified_defs": verified_defs,
        "uncovered_defs": uncovered_defs,
        "disconnected_specs": disconnected_specs,
    }


def print_boundary_report(b: dict):
    c = b["counts"]
    print(f"\n{'=' * 78}")
    print(f"EXECUTION-TO-PROOF BOUNDARY CUT (§1 / U10a / SW10)")
    print(f"{'=' * 78}")
    print(f"Boundary Verdict: {b['verdict']}  |  Entries: {[display_name(e) for e in b['entries']]}")
    print(
        f"Reachable exec defs: {c['reachable_exec_defs']}  |  "
        f"Verified bridges: {c['verified_defs']} ({c['coverage_pct']}%)  |  "
        f"Trust escapes: {c['trust_escapes']}  |  "
        f"Uncovered premises: {c['uncovered_defs']}  |  "
        f"Disconnected specs: {c['disconnected_specs']}"
    )
    if b["fail_reasons"]:
        print(f"  FAIL reasons: {'; '.join(b['fail_reasons'])}")
    if b["warn_reasons"]:
        print(f"  WARN reasons: {'; '.join(b['warn_reasons'])}")

    if b["trust_escapes"]:
        print("\n[EXEC-TRUST-ESCAPE] Reachable runtime escapes on the execution path:")
        for item in b["trust_escapes"][:20]:
            path_s = " -> ".join(item["call_path"])
            print(f"    ! {display_name(item['def'])} ({', '.join(item['reasons'])})  path: {path_s}")

    if b["verified_defs"]:
        print(f"\n[VERIFIED-BRIDGE] Reachable exec defs connected to clean theorems ({len(b['verified_defs'])}):")
        for item in b["verified_defs"][:15]:
            sample = ", ".join(display_name(t) for t in item["sample_theorems"][:3])
            print(f"    + {display_name(item['def'])} ({item['theorem_count']} thm(s), e.g. {sample})")
        if len(b["verified_defs"]) > 15:
            print(f"    ... and {len(b['verified_defs']) - 15} more")

    if b["uncovered_defs"]:
        print(f"\n[UNCOVERED-EXEC] Named unverified premises reachable from entrypoint ({len(b['uncovered_defs'])}):")
        for item in b["uncovered_defs"][:20]:
            path_s = " -> ".join(item["call_path"])
            print(f"    ~ {display_name(item['def'])}  path: {path_s}")
        if len(b["uncovered_defs"]) > 20:
            print(f"    ... and {len(b['uncovered_defs']) - 20} more")

    if b["disconnected_specs"]:
        print(f"\n[DISCONNECTED-SPEC] Clean theorems targeting exec defs unreachable from entrypoint ({len(b['disconnected_specs'])}):")
        for item in b["disconnected_specs"][:20]:
            defs_s = ", ".join(display_name(x) for x in item["unreachable_defs"][:4])
            print(f"    ? {display_name(item['theorem'])} ({item['module']}) -> unreachable defs: [{defs_s}]")
        if len(b["disconnected_specs"]) > 20:
            print(f"    ... and {len(b['disconnected_specs']) - 20} more")


def build_boundary_markdown(b: dict) -> str:
    c = b["counts"]
    lines = [
        "## Execution-to-Proof Boundary Cut",
        "",
        f"- **Boundary Verdict:** `{b['verdict']}`",
        f"- **Entrypoints:** `{[display_name(e) for e in b['entries']]}`",
        f"- **Coverage:** {c['verified_defs']} / {c['reachable_exec_defs']} reachable exec defs ({c['coverage_pct']}%)",
        f"- **Trust Escapes:** {c['trust_escapes']} | **Uncovered Premises:** {c['uncovered_defs']} | **Disconnected Specs:** {c['disconnected_specs']}",
        "",
    ]
    for item in b["trust_escapes"][:20]:
        lines.append(
            f"- `EXEC-TRUST-ESCAPE`: `{display_name(item['def'])}` ({', '.join(item['reasons'])}) via `{' -> '.join(item['call_path'])}`"
        )
    for item in b["disconnected_specs"][:20]:
        defs_s = ", ".join(display_name(x) for x in item["unreachable_defs"][:4])
        lines.append(f"- `DISCONNECTED-SPEC`: `{display_name(item['theorem'])}` -> unreachable `[{defs_s}]`")
    for item in b["uncovered_defs"][:20]:
        lines.append(f"- `UNCOVERED-EXEC`: `{display_name(item['def'])}` via `{' -> '.join(item['call_path'])}`")
    lines.append("")
    return "\n".join(lines)
