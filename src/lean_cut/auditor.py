#!/usr/bin/env python3
"""VI Cut-Preserving Proof Auditor for compiled Lean 4 kernel terms.

Reads JSONL emitted by export_kernel.lean and audits 4 VI levels:
  Level 1 (Spec & Trust Boundary): sorryAx, custom axioms, native_decide/bv_decide/trustCompiler,
      unsafe/@[implemented_by]/@[extern] leaks, collapsed/degenerate specification defs,
      kernel-verified semantic vacuity (∀ x, ¬P x) and tautological conclusions (∀ x, Q x without P),
      and vacuous False.elim ignoring an explicit hypothesis.
  Level 2 (VC111 + U9 Exact Image): live use of explicit Prop hypotheses (pruning dead
      let/have chains), unused Prop typeclasses ([StrictLT], [LawfulBEq], ...), and
      structure field projection audits (which fields of a struct binder enter the proof).
  Level 3 (SW10 + EF12 Cut Skeleton): unfolded tree vs. deduplicated DAG blowup with
      exact culprit hot subterm, Tarjan SCC rings, bottom-up rank, bottleneck lemmas.
  Level 4 (Cut Certificate & CI Gate): deterministic SHA-256 certificate JSON,
      GitHub-ready Markdown report, and --strict CI exit code.
"""
import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict

EQ_LEMMA_RE = re.compile(
    r"\.(eq_\d+|eq_unfold|induct|induct_unfolding|fun_cases|fun_cases_unfolding|match_\d+|proof_\d+|congr_simp)$"
)
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPILER_AXIOMS = {"Lean.ofReduceBool", "Lean.trustCompiler"}


def is_bv_decide_axiom(ax: str) -> bool:
    return "._native.bv_decide." in ax


def is_native_decide_axiom(ax: str) -> bool:
    return ax in COMPILER_AXIOMS or "._native.native_decide." in ax


def is_compiler_axiom(ax: str) -> bool:
    return is_native_decide_axiom(ax) or is_bv_decide_axiom(ax)


def is_compiler_aux(name: str) -> bool:
    return bool(EQ_LEMMA_RE.search(name)) or "._" in name


def display_name(name: str) -> str:
    if name.startswith("_private."):
        parts = name.split(".0.", 1)
        if len(parts) == 2:
            return f"[priv] {parts[1]}"
    return name


def fmt_binder(b: dict) -> str:
    n = b["name"]
    th = b.get("typeHead", "")
    if n.startswith("inst._@") and th:
        return f"[{th}]"
    return f"{n}:{th}" if th and not b["isExplicit"] else n


def tarjan_scc(nodes, adj):
    index_counter = [0]
    stack = []
    on_stack = set()
    index = {}
    lowlink = {}
    sccs = []
    sys.setrecursionlimit(max(10000, len(nodes) * 4))

    def strongconnect(v):
        index[v] = lowlink[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in index:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], index[w])
        if lowlink[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in nodes:
        if v not in index:
            strongconnect(v)
    return sccs


def analyze(
    path: str,
    label: str,
    include_aux: bool = False,
    allow_bv_decide: bool = False,
    allow_native_decide: bool = False,
) -> dict:
    raw = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or not line.startswith("{"):
                continue
            raw.append(json.loads(line))

    items = [r for r in raw if include_aux or not is_compiler_aux(r["name"])]
    thms = [r for r in items if r["kind"] == "thm"]
    defs = [r for r in items if r["kind"] == "def"]
    opaques = [r for r in items if r["kind"] == "opaque"]
    axioms_decl = [r for r in items if r["kind"] == "axiom"]

    # Index degenerate definitions (Level 1)
    degen_defs = {}
    for d in defs:
        reasons = []
        if d.get("isConstTrue"):
            reasons.append("collapsed-True")
        elif d.get("isConstFalse"):
            reasons.append("collapsed-False")
        elif d.get("isConstantBody") and d.get("explicitParamCount", 0) > 0:
            reasons.append(f"ignores-all-{d['explicitParamCount']}-params")
        if reasons:
            degen_defs[d["name"]] = reasons

    # Level 1: Trust boundary & spec degeneracy + semantic U8-U9 cut checks
    sorry_hits = [r for r in thms if "sorryAx" in r["axioms"]]
    native_decide_hits = [
        r for r in thms
        if any(is_native_decide_axiom(a) for a in r["axioms"])
    ]
    bv_decide_hits = [
        r for r in thms
        if any(is_bv_decide_axiom(a) for a in r["axioms"])
    ]
    custom_ax_hits = []
    for r in thms:
        extra = [
            a for a in r["axioms"]
            if a not in STD_AXIOMS and a != "sorryAx" and not is_compiler_axiom(a)
        ]
        if extra:
            custom_ax_hits.append((extra, r))

    trust_leak_hits = []
    for r in thms:
        leaks = []
        if r.get("unsafeDeps"):
            leaks.append(f"unsafe={r['unsafeDeps']}")
        if r.get("implementedByDeps"):
            leaks.append(f"implemented_by={r['implementedByDeps']}")
        if r.get("externDeps"):
            leaks.append(f"extern={r['externDeps']}")
        if leaks:
            trust_leak_hits.append((leaks, r))

    spec_degen_hits = []
    for r in thms:
        bad = []
        for tc in r.get("typeConsts", []):
            if tc in degen_defs:
                bad.append(f"{display_name(tc)}({','.join(degen_defs[tc])})")
        if bad:
            spec_degen_hits.append((bad, r))

    semantic_vacuous_hits = [r for r in thms if r.get("vacuousPremises")]
    semantic_tautology_hits = [r for r in thms if r.get("tautologyGoal")]
    semantic_redundant_hits = [
        (r.get("redundantPropBinders", []), r)
        for r in thms
        if r.get("redundantPropBinders")
    ]
    self_identity_hits = [
        r for r in thms
        if r.get("isSelfIdentityGoal")
        and not r.get("isInstance", False)
        and not any(tok in r["name"].split(".")[-1].lower() for tok in ("refl", "rfl", "trivial"))
    ]

    ax_counts = Counter()
    for r in thms:
        for a in r["axioms"]:
            ax_counts[a] += 1

    # Level 2: VC111, VC12 & U6/U9 Whole-Graph Transitive Liveness
    # 2a. Direct unused binders
    unused_explicit_prop = []
    unused_implicit_prop = []
    unused_instance_prop = []

    # Build whole-graph forwarding table for transitive Prop binder liveness (O(V + E))
    binder_slots: dict[tuple[str, int], tuple[dict, dict]] = {}
    for r in thms:
        for idx, b in enumerate(r.get("binders", [])):
            binder_slots[(r["name"], idx)] = (r, b)

    live_prop_slots: set[tuple[str, int]] = set()
    rev_prop_fwd: dict[tuple[str, int], list[tuple[str, int]]] = defaultdict(list)

    for (tname, idx), (_r, b) in binder_slots.items():
        if b["usedInType"] or b.get("directUseInProof", b["usedInProof"]):
            live_prop_slots.add((tname, idx))
            continue
        if b["usedInProof"]:
            fwds = b.get("forwardedTo", [])
            if not fwds:
                # Non-Prop or older JSONL lacking forwardedTo -> conservatively live
                live_prop_slots.add((tname, idx))
            else:
                for tag in fwds:
                    tgt_name, tgt_idx_s = tag.rsplit("#", 1)
                    tgt = (tgt_name, int(tgt_idx_s))
                    if tgt not in binder_slots:
                        # Conservative: target is eta-contracted or unaudited -> treat as live
                        live_prop_slots.add((tname, idx))
                    else:
                        rev_prop_fwd[tgt].append((tname, idx))

    queue = list(live_prop_slots)
    while queue:
        cur = queue.pop()
        for src in rev_prop_fwd.get(cur, ()):
            if src not in live_prop_slots:
                live_prop_slots.add(src)
                queue.append(src)

    transitive_unused_explicit_prop = []
    transitive_unused_implicit_prop = []

    for r in thms:
        exp_up = []
        imp_up = []
        trans_exp_up = []
        trans_imp_up = []
        for idx, b in enumerate(r.get("binders", [])):
            if not b["isProp"] or b["usedInType"]:
                continue
            if not b["usedInProof"]:
                if b["isExplicit"]:
                    exp_up.append(fmt_binder(b))
                else:
                    imp_up.append(fmt_binder(b))
            elif (r["name"], idx) not in live_prop_slots:
                # Transitively dead: forwarded ONLY into dead slots of downstream target theorems
                via = sorted({tag.rsplit("#", 1)[0] for tag in b.get("forwardedTo", [])})
                entry = {"binder": fmt_binder(b), "via": via}
                if b["isExplicit"]:
                    trans_exp_up.append(entry)
                elif not r.get("isInstance", False):
                    trans_imp_up.append(entry)
        if exp_up:
            unused_explicit_prop.append((exp_up, r))
        if imp_up:
            if r.get("isInstance", False):
                unused_instance_prop.append((imp_up, r))
            else:
                unused_implicit_prop.append((imp_up, r))
        if trans_exp_up:
            transitive_unused_explicit_prop.append((trans_exp_up, r))
        if trans_imp_up:
            transitive_unused_implicit_prop.append((trans_imp_up, r))

    # 2b. Whole-graph transitive structure field projection fixpoint across theorems AND defs (U6/U9)
    struct_slots: dict[tuple[str, int], tuple[dict, dict]] = {}
    for r in thms:
        for sa in r.get("structAudits", []):
            b_idx = sa.get("binderIndex")
            if b_idx is not None:
                struct_slots[(r["name"], b_idx)] = (r, sa)
    for d in defs:
        for sa in d.get("structAudits", []):
            b_idx = sa.get("binderIndex")
            if b_idx is not None:
                struct_slots[(d["name"], b_idx)] = (d, sa)

    eff_used_fields: dict[tuple[str, int], set[str]] = {}
    eff_escaped: dict[tuple[str, int], bool] = {}
    struct_fwd_edges: dict[tuple[str, int], list[tuple[str, int]]] = {}

    for key, (_r, sa) in struct_slots.items():
        eff_used_fields[key] = set(sa.get("usedFieldsInProof", []))
        esc = bool(sa.get("escapedWholeInProof", True))
        valid_targets = []
        for tag in sa.get("forwardedTo", []):
            tgt_name, tgt_idx_s = tag.rsplit("#", 1)
            tgt = (tgt_name, int(tgt_idx_s))
            if tgt not in struct_slots or struct_slots[tgt][1]["structName"] != sa["structName"]:
                esc = True
            else:
                valid_targets.append(tgt)
        eff_escaped[key] = esc
        struct_fwd_edges[key] = valid_targets

    changed = True
    while changed:
        changed = False
        for key, tgts in struct_fwd_edges.items():
            for tgt in tgts:
                if eff_escaped[tgt] and not eff_escaped[key]:
                    eff_escaped[key] = True
                    changed = True
                before = len(eff_used_fields[key])
                eff_used_fields[key].update(eff_used_fields[tgt])
                if len(eff_used_fields[key]) > before:
                    changed = True

    struct_field_hits = []
    for r in thms:
        for sa in r.get("structAudits", []):
            b_idx = sa.get("binderIndex")
            key = (r["name"], b_idx) if b_idx is not None else None
            if key is not None and key in eff_escaped:
                esc = eff_escaped[key]
                used_set = eff_used_fields[key]
                unused_list = [f for f in sa.get("allFields", []) if f not in used_set]
                if not esc and unused_list:
                    sa_eff = dict(sa)
                    sa_eff["usedFieldsInProof"] = [f for f in sa.get("allFields", []) if f in used_set]
                    sa_eff["unusedFieldsInProof"] = unused_list
                    sa_eff["transitive"] = bool(sa.get("forwardedTo"))
                    struct_field_hits.append((sa_eff, r))
            elif not sa.get("escapedWholeInProof", True) and sa.get("unusedFieldsInProof"):
                struct_field_hits.append((sa, r))

    false_elim_with_unused = [
        (exp_up, r) for exp_up, r in unused_explicit_prop if r["usesFalseElim"]
    ]
    trivial_with_unused_prop = [
        (exp_up, r) for exp_up, r in unused_explicit_prop if r["isTrivialBody"]
    ]

    # Level 3: SW10 + EF12
    total_dag = sum(r["dagNodes"] for r in thms)
    total_tree = sum(r["treeNodes"] for r in thms)
    global_ratio = total_tree / max(1, total_dag)

    thm_set = {r["name"] for r in thms}
    deps = {}
    rev_deps = defaultdict(set)
    for r in thms:
        u = r["name"]
        d = [c for c in r["proofConsts"] if c in thm_set and c != u]
        deps[u] = set(d)
        for v in d:
            rev_deps[v].add(u)

    sccs = tarjan_scc(list(thm_set), deps)
    nontrivial_rings = [c for c in sccs if len(c) > 1]

    rank = {}
    def get_rank(u):
        if u in rank:
            return rank[u]
        rank[u] = 0 if not deps[u] else 1 + max(get_rank(v) for v in deps[u])
        return rank[u]
    if not nontrivial_rings:
        for u in thm_set:
            get_rank(u)

    trans_dependents = {}
    for v in thm_set:
        seen = set()
        q = list(rev_deps[v])
        while q:
            cur = q.pop()
            if cur not in seen:
                seen.add(cur)
                q.extend(rev_deps[cur])
        trans_dependents[v] = len(seen)

    roots = [u for u in thm_set if not rev_deps[u]]
    isolated = [u for u in thm_set if not rev_deps[u] and not deps[u]]
    max_rank = max(rank.values()) if rank else 0

    # Level 4: Deterministic Cut Certificate & Gate Verdict
    fail_reasons = []
    warn_reasons = []
    if sorry_hits:
        fail_reasons.append(f"{len(sorry_hits)} sorryAx leak(s)")
    if custom_ax_hits:
        fail_reasons.append(f"{len(custom_ax_hits)} custom axiom use(s)")
    if native_decide_hits and not allow_native_decide:
        fail_reasons.append(f"{len(native_decide_hits)} native_decide/trustCompiler use(s)")
    if bv_decide_hits and not allow_bv_decide:
        fail_reasons.append(f"{len(bv_decide_hits)} bv_decide native axiom use(s)")
    if trust_leak_hits:
        fail_reasons.append(f"{len(trust_leak_hits)} unsafe/@[implemented_by]/@[extern] leak(s)")
    if spec_degen_hits:
        fail_reasons.append(f"{len(spec_degen_hits)} theorem(s) using collapsed/degenerate spec def")
    if semantic_vacuous_hits:
        fail_reasons.append(f"{len(semantic_vacuous_hits)} theorem(s) with semantically vacuous premises")
    if semantic_tautology_hits:
        fail_reasons.append(f"{len(semantic_tautology_hits)} theorem(s) with tautological goal (holds without Prop premises)")
    if semantic_redundant_hits:
        fail_reasons.append(f"{len(semantic_redundant_hits)} theorem(s) with semantically redundant Prop hypothesis")
    if unused_explicit_prop:
        fail_reasons.append(f"{len(unused_explicit_prop)} theorem(s) with unused explicit Prop hypothesis")
    if transitive_unused_explicit_prop:
        fail_reasons.append(f"{len(transitive_unused_explicit_prop)} theorem(s) with transitively unused explicit Prop hypothesis")

    if unused_implicit_prop:
        warn_reasons.append(f"{len(unused_implicit_prop)} theorem(s) with unused Prop typeclass binder")
    if transitive_unused_implicit_prop:
        warn_reasons.append(f"{len(transitive_unused_implicit_prop)} theorem(s) with transitively unused Prop typeclass binder")
    if self_identity_hits:
        warn_reasons.append(f"{len(self_identity_hits)} theorem(s) with syntactic self-identity goal (e = e / e ↔ e / True)")
    if struct_field_hits:
        warn_reasons.append(f"{len(struct_field_hits)} struct binder(s) with unused fields in proof")
    if bv_decide_hits and allow_bv_decide:
        warn_reasons.append(f"{len(bv_decide_hits)} bv_decide use(s) (allowed by policy)")
    if native_decide_hits and allow_native_decide:
        warn_reasons.append(f"{len(native_decide_hits)} native_decide use(s) (allowed by policy)")

    verdict = "FAIL" if fail_reasons else ("WARN" if warn_reasons else "PASS")

    # Alpha-invariant statement & spec-definition fingerprints for `lean-cut diff`
    def_hashes = {}
    for d in defs:
        cb = d.get("canonicalBody", "")
        if cb:
            def_hashes[d["name"]] = hashlib.sha256(cb.encode("utf-8")).hexdigest()[:16]

    def_set = set(def_hashes.keys())
    theorem_index = {}
    for r in thms:
        ct = r.get("canonicalType", "")
        type_hash = hashlib.sha256(ct.encode("utf-8")).hexdigest()[:16] if ct else ""
        theorem_index[r["name"]] = {
            "module": r["module"],
            "type_sha256": type_hash,
            "spec_defs": sorted(c for c in r.get("typeConsts", []) if c in def_set),
            "dag_nodes": r["dagNodes"],
            "tree_nodes": r["treeNodes"],
        }

    canonical_digest_payload = [
        {
            "name": r["name"],
            "module": r["module"],
            "type_sha256": theorem_index[r["name"]]["type_sha256"],
            "axioms": sorted(r["axioms"]),
            "dagNodes": r["dagNodes"],
            "unusedProp": sorted(r.get("unusedPropBinders", [])),
            "deadBindingProp": sorted(r.get("deadBindingPropBinders", [])),
            "redundantProp": sorted(r.get("redundantPropBinders", [])),
            "vacuousPremises": bool(r.get("vacuousPremises", False)),
            "tautologyGoal": bool(r.get("tautologyGoal", False)),
            "trustLeaks": sorted(
                r.get("unsafeDeps", []) + r.get("implementedByDeps", []) + r.get("externDeps", [])
            ),
        }
        for r in sorted(thms, key=lambda x: x["name"])
    ]
    cert_sha256 = hashlib.sha256(
        json.dumps(canonical_digest_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    return {
        "label": label,
        "verdict": verdict,
        "certificate_sha256": cert_sha256,
        "fail_reasons": fail_reasons,
        "warn_reasons": warn_reasons,
        "counts": {
            "raw_items": len(raw),
            "theorems": len(thms),
            "defs": len(defs),
            "opaques": len(opaques),
            "declared_axioms": len(axioms_decl),
        },
        "raw_defs": defs + opaques,
        "fingerprints": {
            "theorems": theorem_index,
            "defs": def_hashes,
        },
        "level1": {
            "axiom_footprint": dict(ax_counts),
            "sorry_hits": sorry_hits,
            "custom_ax_hits": custom_ax_hits,
            "native_decide_hits": native_decide_hits,
            "bv_decide_hits": bv_decide_hits,
            "trust_leak_hits": trust_leak_hits,
            "spec_degen_hits": spec_degen_hits,
            "semantic_vacuous_hits": semantic_vacuous_hits,
            "semantic_tautology_hits": semantic_tautology_hits,
            "semantic_redundant_hits": semantic_redundant_hits,
            "self_identity_hits": self_identity_hits,
            "false_elim_with_unused": false_elim_with_unused,
            "trivial_with_unused_prop": trivial_with_unused_prop,
        },
        "level2": {
            "unused_explicit_prop": unused_explicit_prop,
            "transitive_unused_explicit_prop": transitive_unused_explicit_prop,
            "unused_implicit_prop": unused_implicit_prop,
            "transitive_unused_implicit_prop": transitive_unused_implicit_prop,
            "unused_instance_prop": unused_instance_prop,
            "struct_field_hits": struct_field_hits,
        },
        "level3": {
            "total_dag": total_dag,
            "total_tree": total_tree,
            "global_ratio": global_ratio,
            "thms": thms,
            "internal_edges": sum(len(v) for v in deps.values()),
            "nontrivial_rings": len(nontrivial_rings),
            "max_rank": max_rank,
            "roots": len(roots),
            "isolated": len(isolated),
            "rev_deps": rev_deps,
            "rank": rank,
            "trans_dependents": trans_dependents,
        },
    }


def print_text_report(res: dict):
    c = res["counts"]
    l1 = res["level1"]
    l2 = res["level2"]
    l3 = res["level3"]

    print(f"\n{'=' * 78}")
    print(f"VI CUT-PRESERVING PROOF AUDIT: {res['label']}")
    print(f"{'=' * 78}")
    print(
        f"Verdict: {res['verdict']}  |  Cut Certificate SHA-256: {res['certificate_sha256'][:16]}..."
    )
    print(
        f"Items: {c['raw_items']}  |  Theorems: {c['theorems']}  |  Defs: {c['defs']}  |  Declared axioms: {c['declared_axioms']}"
    )
    if res["fail_reasons"]:
        print(f"  FAIL reasons: {'; '.join(res['fail_reasons'])}")
    if res["warn_reasons"]:
        print(f"  WARN reasons: {'; '.join(res['warn_reasons'])}")

    print("\n[LEVEL 1] SPEC DEGENERACY, SEMANTIC CUT & TRUST BOUNDARY")
    print(f"    Axiom footprint across {c['theorems']} theorems: {l1['axiom_footprint']}")
    print(f"    sorryAx leaks: {len(l1['sorry_hits'])}")
    for r in l1["sorry_hits"][:10]:
        print(f"      ! SORRY: {display_name(r['name'])} ({r['module']})")
    print(f"    Custom/non-standard axioms: {len(l1['custom_ax_hits'])}")
    for extra, r in l1["custom_ax_hits"][:10]:
        print(f"      ! CUSTOM AXIOM {extra}: {display_name(r['name'])} ({r['module']})")
    print(f"    native_decide / trustCompiler: {len(l1['native_decide_hits'])}")
    for r in l1["native_decide_hits"][:10]:
        print(f"      ! NATIVE-DECIDE: {display_name(r['name'])} ({r['module']})")
    if l1["bv_decide_hits"]:
        print(f"    bv_decide native axioms: {len(l1['bv_decide_hits'])}")
        for r in l1["bv_decide_hits"][:10]:
            print(f"      ! BV-DECIDE: {display_name(r['name'])} ({r['module']})")
    print(f"    unsafe / @[implemented_by] / @[extern] leaks: {len(l1['trust_leak_hits'])}")
    for leaks, r in l1["trust_leak_hits"][:10]:
        print(f"      ! TRUST-LEAK: {display_name(r['name'])} ({r['module']}): {', '.join(leaks)}")
    print(f"    Theorems relying on collapsed/degenerate spec defs: {len(l1['spec_degen_hits'])}")
    for bad, r in l1["spec_degen_hits"][:15]:
        print(f"      ! DEGEN-SPEC: {display_name(r['name'])} ({r['module']}): {', '.join(bad)}")
    print(f"    Semantically vacuous premises (kernel proved ∀ x, ¬P x): {len(l1['semantic_vacuous_hits'])}")
    for r in l1["semantic_vacuous_hits"][:15]:
        vcore = r.get("vacuousCore", [])
        vc_s = f"  [minimal contradictory core={vcore}]" if vcore else ""
        print(f"      ! SEMANTIC-VACUOUS: {display_name(r['name'])} ({r['module']}){vc_s}")
    print(f"    Tautological goals (kernel proved Q without explicit Prop premises): {len(l1['semantic_tautology_hits'])}")
    for r in l1["semantic_tautology_hits"][:15]:
        print(f"      ! TAUTOLOGY-GOAL: {display_name(r['name'])} ({r['module']})")
    print(f"    Semantically redundant Prop hypotheses (VC111 joint minimal core): {len(l1['semantic_redundant_hits'])}")
    for red, r in l1["semantic_redundant_hits"][:15]:
        jdrop = r.get("jointlyDroppablePropBinders", red)
        mcore = r.get("minimalPremiseCore", [])
        overlap = r.get("vc111Overlap", False)
        if overlap:
            detail = f"leave-one-out={red}, jointly_droppable={jdrop}, minimal_core={mcore}  [VC111-OVERLAP: do NOT drop all simultaneously]"
        else:
            detail = f"jointly_droppable={jdrop}, minimal_core={mcore}"
        print(f"      ! SEMANTIC-REDUNDANT: {display_name(r['name'])} ({r['module']}): {detail}")
    if l1.get("self_identity_hits"):
        print(f"    Syntactic self-identity goals (e = e / e ↔ e / True): {len(l1['self_identity_hits'])}")
        for r in l1["self_identity_hits"][:15]:
            print(f"      ~ SELF-IDENTITY: {display_name(r['name'])} ({r['module']})")
    if l1["false_elim_with_unused"]:
        print(f"    Vacuous False.elim ignoring an explicit Prop hypothesis: {len(l1['false_elim_with_unused'])}")
        for exp_up, r in l1["false_elim_with_unused"][:10]:
            print(f"      ! VACUOUS-BYPASS: {display_name(r['name'])} (unused Prop: {exp_up})")

    print("\n[LEVEL 2] VC111 & U9 EXACT IMAGE — UNUSED HYPOTHESES, TYPECLASSES & STRUCT FIELDS")
    print(
        f"    Unused EXPLICIT Prop hypotheses: {len(l2['unused_explicit_prop'])} / {c['theorems']}"
    )
    for up, r in sorted(l2["unused_explicit_prop"], key=lambda x: (-len(x[0]), -x[1]["dagNodes"]))[:20]:
        flags = []
        if r.get("deadBindingPropBinders"):
            flags.append(f"dead-binding={r['deadBindingPropBinders']}")
        if r["usesFalseElim"]:
            flags.append("False.elim")
        if r["isTrivialBody"]:
            flags.append("trivial-body")
        flag_s = f"  [{', '.join(flags)}]" if flags else ""
        print(f"      - {display_name(r['name'])} ({r['module']}): unused Prop = {up}{flag_s}")
    if l2.get("transitive_unused_explicit_prop"):
        print(
            f"    Transitively unused EXPLICIT Prop hypotheses (forwarded only into dead slots): {len(l2['transitive_unused_explicit_prop'])}"
        )
        for entries, r in l2["transitive_unused_explicit_prop"][:15]:
            desc = ", ".join(f"{e['binder']} via {[display_name(v) for v in e['via']]}" for e in entries)
            print(f"      - [TRANSITIVE] {display_name(r['name'])} ({r['module']}): {desc}")
    print(
        f"    Unused IMPLICIT/typeclass Prop binders (theorems): {len(l2['unused_implicit_prop'])} / {c['theorems']}"
    )
    for up, r in sorted(l2["unused_implicit_prop"], key=lambda x: (-len(x[0]), -x[1]["dagNodes"]))[:15]:
        print(f"      ~ (typeclass/imp) {display_name(r['name'])} ({r['module']}): {up}")
    if len(l2["unused_implicit_prop"]) > 15:
        print(f"      ... and {len(l2['unused_implicit_prop']) - 15} more")
    if l2.get("transitive_unused_implicit_prop"):
        print(
            f"    Transitively unused Prop typeclasses (theorems, multi-hop dead chains): {len(l2['transitive_unused_implicit_prop'])}"
        )
        for entries, r in l2["transitive_unused_implicit_prop"][:15]:
            desc = ", ".join(f"{e['binder']} via {[display_name(v) for v in e['via']]}" for e in entries)
            print(f"      ~ [TRANSITIVE] {display_name(r['name'])} ({r['module']}): {desc}")
        if len(l2["transitive_unused_implicit_prop"]) > 15:
            print(f"      ... and {len(l2['transitive_unused_implicit_prop']) - 15} more")
    if l2["unused_instance_prop"]:
        print(
            f"    Unused Prop typeclasses on `instance` decls (info — may be search guards): {len(l2['unused_instance_prop'])}"
        )
        for up, r in sorted(l2["unused_instance_prop"], key=lambda x: (-len(x[0]), -x[1]["dagNodes"]))[:10]:
            print(f"      i (instance-guard?) {display_name(r['name'])} ({r['module']}): {up}")
        if len(l2["unused_instance_prop"]) > 10:
            print(f"      ... and {len(l2['unused_instance_prop']) - 10} more")
    print(
        f"    Structure binders with unused fields in proof: {len(l2['struct_field_hits'])}"
    )
    for sa, r in sorted(
        l2["struct_field_hits"],
        key=lambda x: (-len(x[0]["unusedFieldsInProof"]), -x[1]["dagNodes"]),
    )[:15]:
        print(
            f"      ~ {display_name(r['name'])} ({sa['binderName']} : {sa['structName']}): "
            f"used={sa['usedFieldsInProof']}  UNUSED={sa['unusedFieldsInProof']}"
        )
    if len(l2["struct_field_hits"]) > 15:
        print(f"      ... and {len(l2['struct_field_hits']) - 15} more")

    print("\n[LEVEL 3] SW10 & EF12 — TACTIC BLOWUP HOTSPOTS & CUT SKELETON")
    print(
        f"    Total DAG nodes: {l3['total_dag']:,}  |  Total tree nodes: {l3['total_tree']:,}  |  Global ratio: {l3['global_ratio']:.1f}x"
    )
    thms = l3["thms"]
    ratios = [(r["treeNodes"] / max(1, r["dagNodes"]), r) for r in thms if r["dagNodes"] >= 50]
    print("    Top 8 highest SW10 blowup ratios (DAG >= 50) + hotspot subterm:")
    for rat, r in sorted(ratios, key=lambda x: -x[0])[:8]:
        hot = r.get("hotSubterm")
        hot_s = (
            f"  hotspot: {hot['head']} (size={hot['subtreeNodes']:,}, parents={hot['directParents']})"
            if hot
            else ""
        )
        print(
            f"      - {display_name(r['name'])}: {rat:.1f}x (tree={r['treeNodes']:,} vs DAG={r['dagNodes']:,}){hot_s}"
        )
    print(
        f"    Internal theorem edges: {l3['internal_edges']}  |  SCC rings (>1): {l3['nontrivial_rings']}  |  Max rank: {l3['max_rank']}"
    )
    print(
        f"    Top-level theorems (in-deg 0): {l3['roots']}  |  Isolated leaves: {l3['isolated']}"
    )
    print("    Top 8 load-bearing bottleneck lemmas (transitive dependents):")
    for v, cnt in sorted(l3["trans_dependents"].items(), key=lambda x: (-x[1], x[0]))[:8]:
        if cnt == 0:
            break
        print(
            f"      - {display_name(v)}: supports {cnt} downstream (direct={len(l3['rev_deps'][v])}, rank={l3['rank'].get(v, -1)})"
        )


def build_certificate_json(res: dict) -> dict:
    l1 = res["level1"]
    l2 = res["level2"]
    l3 = res["level3"]
    return {
        "schema": "vi-cut-certificate/v3",
        "label": res["label"],
        "verdict": res["verdict"],
        "certificate_sha256": res["certificate_sha256"],
        "fail_reasons": res["fail_reasons"],
        "warn_reasons": res["warn_reasons"],
        "counts": res["counts"],
        "fingerprints": res["fingerprints"],
        "level1_summary": {
            "axiom_footprint": l1["axiom_footprint"],
            "sorry": [r["name"] for r in l1["sorry_hits"]],
            "custom_axioms": [{"theorem": r["name"], "axioms": ax} for ax, r in l1["custom_ax_hits"]],
            "native_decide": [r["name"] for r in l1["native_decide_hits"]],
            "bv_decide": [r["name"] for r in l1["bv_decide_hits"]],
            "trust_leaks": [{"theorem": r["name"], "leaks": lk} for lk, r in l1["trust_leak_hits"]],
            "degenerate_specs": [{"theorem": r["name"], "defs": bad} for bad, r in l1["spec_degen_hits"]],
            "semantic_vacuous": [r["name"] for r in l1["semantic_vacuous_hits"]],
            "semantic_vacuous_cores": [
                {"theorem": r["name"], "core": r.get("vacuousCore", [])}
                for r in l1["semantic_vacuous_hits"]
            ],
            "semantic_tautology": [r["name"] for r in l1["semantic_tautology_hits"]],
            "self_identity_goals": [r["name"] for r in l1.get("self_identity_hits", [])],
            "semantic_redundant": [
                {
                    "theorem": r["name"],
                    "redundant": red,
                    "jointly_droppable": r.get("jointlyDroppablePropBinders", red),
                    "minimal_core": r.get("minimalPremiseCore", []),
                    "vc111_overlap": bool(r.get("vc111Overlap", False)),
                }
                for red, r in l1["semantic_redundant_hits"]
            ],
            "vacuous_false_elim": [{"theorem": r["name"], "unused": up} for up, r in l1["false_elim_with_unused"]],
        },
        "level2_summary": {
            "unused_explicit_prop": [
                {
                    "theorem": r["name"],
                    "module": r["module"],
                    "unused": up,
                    "dead_binding": r.get("deadBindingPropBinders", []),
                }
                for up, r in l2["unused_explicit_prop"]
            ],
            "transitive_unused_explicit_prop": [
                {"theorem": r["name"], "module": r["module"], "entries": entries}
                for entries, r in l2.get("transitive_unused_explicit_prop", [])
            ],
            "unused_implicit_prop": [
                {"theorem": r["name"], "module": r["module"], "unused": up}
                for up, r in l2["unused_implicit_prop"]
            ],
            "transitive_unused_implicit_prop": [
                {"theorem": r["name"], "module": r["module"], "entries": entries}
                for entries, r in l2.get("transitive_unused_implicit_prop", [])
            ],
            "unused_instance_prop": [
                {"instance": r["name"], "module": r["module"], "unused": up}
                for up, r in l2["unused_instance_prop"]
            ],
            "unused_struct_fields": [
                {
                    "theorem": r["name"],
                    "binder": sa["binderName"],
                    "struct": sa["structName"],
                    "used": sa["usedFieldsInProof"],
                    "unused": sa["unusedFieldsInProof"],
                    "transitive": bool(sa.get("transitive", False)),
                }
                for sa, r in l2["struct_field_hits"]
            ],
        },
        "level3_summary": {
            "total_dag": l3["total_dag"],
            "total_tree": l3["total_tree"],
            "global_ratio": round(l3["global_ratio"], 2),
            "internal_edges": l3["internal_edges"],
            "scc_rings": l3["nontrivial_rings"],
            "max_rank": l3["max_rank"],
            "top_bottlenecks": [
                {"theorem": v, "downstream": cnt}
                for v, cnt in sorted(l3["trans_dependents"].items(), key=lambda x: (-x[1], x[0]))[:10]
                if cnt > 0
            ],
        },
    }


def build_markdown_report(res: dict) -> str:
    cert = build_certificate_json(res)
    badge = {"PASS": "PASS", "WARN": "WARN", "FAIL": "FAIL"}[res["verdict"]]
    lines = [
        f"# lean-cut Certificate: {res['label']}",
        "",
        f"- **Verdict:** `{badge}`",
        f"- **Certificate SHA-256:** `{res['certificate_sha256']}`",
        f"- **Audited:** {res['counts']['theorems']} theorems, {res['counts']['defs']} definitions, {res['counts']['declared_axioms']} declared axioms",
        f"- **Kernel Blowup:** {cert['level3_summary']['total_dag']:,} DAG nodes -> {cert['level3_summary']['total_tree']:,} tree nodes ({cert['level3_summary']['global_ratio']}x)",
        "",
    ]
    if res["fail_reasons"]:
        lines.append("## Gate Failures")
        for x in res["fail_reasons"]:
            lines.append(f"- {x}")
        lines.append("")
    if res["warn_reasons"]:
        lines.append("## Warnings (Weakening Opportunities)")
        for x in res["warn_reasons"]:
            lines.append(f"- {x}")
        lines.append("")

    l1 = cert["level1_summary"]
    if any([
        l1["sorry"], l1["custom_axioms"], l1["native_decide"], l1["bv_decide"],
        l1["trust_leaks"], l1["degenerate_specs"], l1["semantic_vacuous"],
        l1["semantic_tautology"], l1["semantic_redundant"], l1.get("self_identity_goals"),
    ]):
        lines.append("## Level 1 Findings (Spec, Semantic Cut & Trust Boundary)")
        for n in l1["sorry"]:
            lines.append(f"- `SORRY`: `{display_name(n)}`")
        for item in l1["custom_axioms"]:
            lines.append(f"- `CUSTOM AXIOM`: `{display_name(item['theorem'])}` uses `{item['axioms']}`")
        for n in l1["native_decide"]:
            lines.append(f"- `NATIVE-DECIDE`: `{display_name(n)}`")
        for n in l1["bv_decide"]:
            lines.append(f"- `BV-DECIDE`: `{display_name(n)}`")
        for item in l1["trust_leaks"]:
            lines.append(f"- `TRUST-LEAK`: `{display_name(item['theorem'])}` -> `{item['leaks']}`")
        for item in l1["degenerate_specs"]:
            lines.append(f"- `DEGEN-SPEC`: `{display_name(item['theorem'])}` -> `{item['defs']}`")
        vac_cores = {x["theorem"]: x["core"] for x in l1.get("semantic_vacuous_cores", [])}
        for n in l1["semantic_vacuous"]:
            vc = vac_cores.get(n, [])
            vc_s = f" (minimal contradictory core: `{vc}`)" if vc else " (kernel proved premises imply False)"
            lines.append(f"- `SEMANTIC-VACUOUS`: `{display_name(n)}`{vc_s}")
        for n in l1["semantic_tautology"]:
            lines.append(f"- `TAUTOLOGY-GOAL`: `{display_name(n)}` (kernel proved conclusion without explicit Prop premises)")
        for n in l1.get("self_identity_goals", [])[:20]:
            lines.append(f"- `SELF-IDENTITY`: `{display_name(n)}` (syntactic `e = e`, `e ↔ e`, or `True` goal)")
        for item in l1["semantic_redundant"]:
            if item.get("vc111_overlap"):
                lines.append(
                    f"- `SEMANTIC-REDUNDANT`: `{display_name(item['theorem'])}` -> "
                    f"leave-one-out=`{item['redundant']}`, jointly_droppable=`{item['jointly_droppable']}`, "
                    f"minimal_core=`{item['minimal_core']}` (VC111 overlap)"
                )
            else:
                lines.append(
                    f"- `SEMANTIC-REDUNDANT`: `{display_name(item['theorem'])}` -> "
                    f"jointly_droppable=`{item['jointly_droppable']}`, minimal_core=`{item['minimal_core']}`"
                )
        lines.append("")

    l2 = cert["level2_summary"]
    if (
        l2["unused_explicit_prop"]
        or l2.get("transitive_unused_explicit_prop")
        or l2["unused_implicit_prop"]
        or l2.get("transitive_unused_implicit_prop")
        or l2["unused_struct_fields"]
    ):
        lines.append("## Level 2 Findings (Unused Premises, Typeclasses & Struct Fields)")
        for item in l2["unused_explicit_prop"][:25]:
            db = f" (dead-binding: `{item['dead_binding']}`)" if item["dead_binding"] else ""
            lines.append(f"- `UNUSED EXPLICIT PROP`: `{display_name(item['theorem'])}` -> `{item['unused']}`{db}")
        for item in l2.get("transitive_unused_explicit_prop", [])[:25]:
            lines.append(f"- `TRANSITIVE UNUSED EXPLICIT PROP`: `{display_name(item['theorem'])}` -> `{item['entries']}`")
        for item in l2["unused_implicit_prop"][:25]:
            lines.append(f"- `UNUSED TYPECLASS PROP`: `{display_name(item['theorem'])}` -> `{item['unused']}`")
        for item in l2.get("transitive_unused_implicit_prop", [])[:25]:
            lines.append(f"- `TRANSITIVE UNUSED TYPECLASS PROP`: `{display_name(item['theorem'])}` -> `{item['entries']}`")
        for item in l2["unused_struct_fields"][:25]:
            tr = " (transitive)" if item.get("transitive") else ""
            lines.append(
                f"- `UNUSED STRUCT FIELDS`: `{display_name(item['theorem'])}` (`{item['binder']} : {item['struct']}`) unused=`{item['unused']}`{tr}"
            )
        lines.append("")

    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description="VI Cut-Preserving Lean 4 Kernel Auditor")
    parser.add_argument("jsonl_path", help="Path to JSONL generated by export_kernel.lean")
    parser.add_argument("label", nargs="?", default="Lean Project", help="Display label for the report")
    parser.add_argument("--cert", help="Write deterministic JSON Cut Certificate to path")
    parser.add_argument("--markdown", help="Write GitHub-ready Markdown report to path")
    parser.add_argument("--strict", action="store_true", help="Exit with code 1 if verdict is FAIL")
    parser.add_argument("--allow-bv-decide", action="store_true", help="Treat bv_decide native axioms as WARN instead of FAIL")
    parser.add_argument("--allow-native-decide", action="store_true", help="Treat native_decide axioms as WARN instead of FAIL")
    parser.add_argument("--include-aux", action="store_true", help="Include compiler-generated aux lemmas")
    args = parser.parse_args()

    res = analyze(
        args.jsonl_path,
        args.label,
        include_aux=args.include_aux,
        allow_bv_decide=args.allow_bv_decide,
        allow_native_decide=args.allow_native_decide,
    )
    print_text_report(res)

    if args.cert:
        cert = build_certificate_json(res)
        with open(args.cert, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=2, sort_keys=True)
        print(f"\n[Level 4] Wrote Cut Certificate JSON -> {args.cert}")

    if args.markdown:
        md = build_markdown_report(res)
        with open(args.markdown, "w", encoding="utf-8") as f:
            f.write(md)
        print(f"[Level 4] Wrote Markdown Report -> {args.markdown}")

    if args.strict and res["verdict"] == "FAIL":
        sys.exit(1)


if __name__ == "__main__":
    main()
