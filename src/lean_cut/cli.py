#!/usr/bin/env python3
"""CLI entrypoint for lean-cut.

Subcommands:
  lean-cut run [--project DIR] [--entry DEF ...] [--strict-boundary] [--no-lake] [--no-semantic]
               [--allow-bv-decide] [--allow-native-decide] [--label NAME]
               [--cert PATH] [--markdown PATH] [--save-jsonl PATH] [--strict] MODULE [MODULE ...]
  lean-cut boundary [--project DIR] [--entry DEF ...] [--strict-boundary] [--strict]
                    [--json PATH] [--markdown PATH] MODULE [MODULE ...]
  lean-cut diff BASE_CERT HEAD_CERT [--markdown PATH] [--strict]
  lean-cut weaken [--project DIR] [--apply] [--max-waves N] [--no-lake] MODULE [MODULE ...]
  lean-cut audit JSONL [LABEL] [--entry DEF ...] [--cert PATH] [--markdown PATH] [--strict]
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from lean_cut import __version__

from lean_cut.auditor import (
    analyze,
    build_certificate_json,
    build_markdown_report,
    print_text_report,
)
from lean_cut.boundary import (
    analyze_boundary,
    build_boundary_markdown,
    print_boundary_report,
)
from lean_cut.diff import build_diff_markdown, compare_certificates, print_diff_report
from lean_cut.weaken import run_weaken


def exporter_path() -> Path:
    p = Path(__file__).resolve().parent / "lean" / "export_kernel.lean"
    if not p.exists():
        raise FileNotFoundError(f"Bundled export_kernel.lean not found at {p}")
    return p


def run_export_and_audit(args: argparse.Namespace) -> int:
    project_dir = Path(args.project).resolve()
    if not project_dir.is_dir():
        print(f"error: project directory does not exist: {project_dir}", file=sys.stderr)
        return 2

    exp = exporter_path()
    has_lakefile = (project_dir / "lakefile.lean").exists() or (project_dir / "lakefile.toml").exists()
    use_lake = (not args.no_lake) and has_lakefile

    extra_exp_args = ["--no-semantic"] if args.no_semantic else []
    cmd = (
        ["lake", "env", "lean", "--run", str(exp), *extra_exp_args, *args.modules]
        if use_lake
        else ["lean", "--run", str(exp), *extra_exp_args, *args.modules]
    )

    env = os.environ.copy()
    if args.lean_path:
        env["LEAN_PATH"] = args.lean_path

    if args.save_jsonl:
        jsonl_path = Path(args.save_jsonl).resolve()
        jsonl_path.parent.mkdir(parents=True, exist_ok=True)
        cleanup = False
    else:
        tmp = tempfile.NamedTemporaryFile(prefix="lean_cut_", suffix=".jsonl", delete=False)
        jsonl_path = Path(tmp.name)
        tmp.close()
        cleanup = True

    try:
        with open(jsonl_path, "w", encoding="utf-8") as out_f:
            proc = subprocess.run(
                cmd,
                cwd=str(project_dir),
                env=env,
                stdout=out_f,
                stderr=subprocess.PIPE,
                text=True,
            )
        if proc.returncode != 0:
            print(f"error: Lean kernel export failed (exit {proc.returncode}):", file=sys.stderr)
            if proc.stderr:
                print(proc.stderr, file=sys.stderr)
            with open(jsonl_path, encoding="utf-8") as f:
                head = "".join(f.readlines()[:20])
            if head and not head.lstrip().startswith("{"):
                print(head, file=sys.stderr)
            return 2

        label = args.label or f"{project_dir.name} ({', '.join(args.modules)})"
        return emit_report(
            jsonl_path=str(jsonl_path),
            label=label,
            cert_path=args.cert,
            md_path=args.markdown,
            strict=args.strict,
            include_aux=args.include_aux,
            allow_bv_decide=args.allow_bv_decide,
            allow_native_decide=args.allow_native_decide,
            entries=args.entry,
            strict_boundary=args.strict_boundary,
            quiet=args.quiet,
        )
    finally:
        if cleanup and jsonl_path.exists():
            jsonl_path.unlink(missing_ok=True)


def run_boundary_cmd(args: argparse.Namespace) -> int:
    project_dir = Path(args.project).resolve()
    if not project_dir.is_dir():
        print(f"error: project directory does not exist: {project_dir}", file=sys.stderr)
        return 2

    exp = exporter_path()
    has_lakefile = (project_dir / "lakefile.lean").exists() or (project_dir / "lakefile.toml").exists()
    use_lake = (not args.no_lake) and has_lakefile

    extra_exp_args = [] if args.semantic else ["--no-semantic"]
    cmd = (
        ["lake", "env", "lean", "--run", str(exp), *extra_exp_args, *args.modules]
        if use_lake
        else ["lean", "--run", str(exp), *extra_exp_args, *args.modules]
    )

    env = os.environ.copy()
    if args.lean_path:
        env["LEAN_PATH"] = args.lean_path

    tmp = tempfile.NamedTemporaryFile(prefix="lean_cut_boundary_", suffix=".jsonl", delete=False)
    jsonl_path = Path(tmp.name)
    tmp.close()

    try:
        with open(jsonl_path, "w", encoding="utf-8") as out_f:
            proc = subprocess.run(
                cmd,
                cwd=str(project_dir),
                env=env,
                stdout=out_f,
                stderr=subprocess.PIPE,
                text=True,
            )
        if proc.returncode != 0:
            print(f"error: Lean kernel export failed (exit {proc.returncode}):", file=sys.stderr)
            if proc.stderr:
                print(proc.stderr, file=sys.stderr)
            return 2

        res = analyze(str(jsonl_path), f"{project_dir.name} ({', '.join(args.modules)})")
        b = analyze_boundary(res, entries=args.entry, strict_boundary=args.strict_boundary)
        if not args.quiet:
            print_boundary_report(b)
        if args.json:
            Path(args.json).parent.mkdir(parents=True, exist_ok=True)
            Path(args.json).write_text(json.dumps(b, indent=2, sort_keys=True), encoding="utf-8")
        if args.markdown:
            Path(args.markdown).parent.mkdir(parents=True, exist_ok=True)
            Path(args.markdown).write_text(build_boundary_markdown(b), encoding="utf-8")
        if args.strict and b["verdict"] == "FAIL":
            return 1
        return 0
    finally:
        jsonl_path.unlink(missing_ok=True)


def emit_report(
    jsonl_path: str,
    label: str,
    cert_path: str | None,
    md_path: str | None,
    strict: bool,
    include_aux: bool,
    allow_bv_decide: bool = False,
    allow_native_decide: bool = False,
    entries: list[str] | None = None,
    strict_boundary: bool = False,
    quiet: bool = False,
) -> int:
    res = analyze(
        jsonl_path,
        label,
        include_aux=include_aux,
        allow_bv_decide=allow_bv_decide,
        allow_native_decide=allow_native_decide,
    )
    boundary = (
        analyze_boundary(res, entries=entries, strict_boundary=strict_boundary)
        if entries is not None
        else None
    )
    if not quiet:
        print_text_report(res)
        if boundary is not None:
            print_boundary_report(boundary)

    if cert_path:
        cert = build_certificate_json(res)
        if boundary is not None:
            cert["boundary"] = boundary
        Path(cert_path).parent.mkdir(parents=True, exist_ok=True)
        with open(cert_path, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=2, sort_keys=True)
        if not quiet:
            print(f"\n[Level 4] Wrote Cut Certificate JSON -> {cert_path}")

    if md_path:
        md = build_markdown_report(res)
        if boundary is not None:
            md = md + "\n" + build_boundary_markdown(boundary)
        Path(md_path).parent.mkdir(parents=True, exist_ok=True)
        with open(md_path, "w", encoding="utf-8") as f:
            f.write(md)
        if not quiet:
            print(f"[Level 4] Wrote Markdown Report -> {md_path}")

    failed = (res["verdict"] == "FAIL") or (boundary is not None and boundary["verdict"] == "FAIL")
    if strict and failed:
        return 1
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="lean-cut",
        description="Kernel-term auditor, execution-to-proof boundary checker, PR diff gate, and typeclass weakener for Lean 4.",
    )
    parser.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    p_run = sub.add_parser(
        "run",
        help="Export compiled .olean kernel terms from a Lean 4 project and run the 4-level audit.",
    )
    p_run.add_argument("modules", nargs="+", help="Root Lean module names to audit (e.g. MyLib)")
    p_run.add_argument("--project", default=".", help="Path to compiled Lean 4 project (default: .)")
    p_run.add_argument("--no-lake", action="store_true", help="Invoke `lean` directly instead of `lake env lean`")
    p_run.add_argument("--lean-path", default=None, help="Optional LEAN_PATH override when using --no-lake")
    p_run.add_argument("--no-semantic", action="store_true", help="Skip MetaM semantic vacuity & tautology checks")
    p_run.add_argument("--allow-bv-decide", action="store_true", help="Treat bv_decide native axioms as WARN instead of FAIL")
    p_run.add_argument("--allow-native-decide", action="store_true", help="Treat native_decide axioms as WARN instead of FAIL")
    p_run.add_argument("--entry", nargs="+", default=None, help="Execution entrypoint def(s) for execution-to-proof boundary cut")
    p_run.add_argument("--strict-boundary", action="store_true", help="Treat uncovered exec defs & disconnected specs as boundary FAIL")
    p_run.add_argument("--label", default=None, help="Display label for the report and certificate")
    p_run.add_argument("--cert", default=None, help="Write deterministic Cut Certificate JSON to path")
    p_run.add_argument("--markdown", default=None, help="Write GitHub-ready Markdown summary to path")
    p_run.add_argument("--save-jsonl", default=None, help="Persist raw exported kernel JSONL to path")
    p_run.add_argument("--strict", action="store_true", help="Exit with code 1 when verdict is FAIL")
    p_run.add_argument("--include-aux", action="store_true", help="Include compiler-generated aux lemmas")
    p_run.add_argument("--quiet", action="store_true", help="Suppress stdout text report")

    p_aud = sub.add_parser(
        "audit",
        help="Audit a previously exported kernel JSONL file.",
    )
    p_aud.add_argument("jsonl_path", help="Path to kernel JSONL file")
    p_aud.add_argument("label", nargs="?", default="Lean Project", help="Display label")
    p_aud.add_argument("--cert", default=None, help="Write deterministic Cut Certificate JSON to path")
    p_aud.add_argument("--markdown", default=None, help="Write GitHub-ready Markdown summary to path")
    p_aud.add_argument("--allow-bv-decide", action="store_true", help="Treat bv_decide native axioms as WARN instead of FAIL")
    p_aud.add_argument("--allow-native-decide", action="store_true", help="Treat native_decide axioms as WARN instead of FAIL")
    p_aud.add_argument("--entry", nargs="+", default=None, help="Execution entrypoint def(s) for execution-to-proof boundary cut")
    p_aud.add_argument("--strict-boundary", action="store_true", help="Treat uncovered exec defs & disconnected specs as boundary FAIL")
    p_aud.add_argument("--strict", action="store_true", help="Exit with code 1 when verdict is FAIL")
    p_aud.add_argument("--include-aux", action="store_true", help="Include compiler-generated aux lemmas")
    p_aud.add_argument("--quiet", action="store_true", help="Suppress stdout text report")

    p_wk = sub.add_parser(
        "weaken",
        help="Iteratively remove unused Prop typeclass hypotheses until fixpoint (dry-run by default).",
    )
    p_wk.add_argument("modules", nargs="+", help="Root Lean module names to weaken")
    p_wk.add_argument("--project", default=".", help="Path to compiled Lean 4 project (default: .)")
    p_wk.add_argument("--apply", action="store_true", help="Apply edits in-place and rebuild each wave (with auto-rollback on error)")
    p_wk.add_argument("--max-waves", type=int, default=10, help="Maximum transitive fixpoint waves (default: 10)")
    p_wk.add_argument("--no-lake", action="store_true", help="Invoke `lean` directly instead of `lake`")
    p_wk.add_argument("--lean-path", default=None, help="Optional LEAN_PATH override when using --no-lake")

    p_diff = sub.add_parser(
        "diff",
        help="Compare base and head Cut Certificates to block regressions and silent statement tampering in PRs.",
    )
    p_diff.add_argument("base_cert", help="Path to base Cut Certificate JSON")
    p_diff.add_argument("head_cert", help="Path to head Cut Certificate JSON")
    p_diff.add_argument("--markdown", default=None, help="Write Markdown diff summary to path")
    p_diff.add_argument("--allow-type-change", action="store_true", help="Downgrade statement/spec-def changes from FAIL to WARN")
    p_diff.add_argument("--allow-removed", action="store_true", help="Downgrade deleted theorems from FAIL to WARN")
    p_diff.add_argument("--allow-bv-decide", action="store_true", help="Ignore new bv_decide uses")
    p_diff.add_argument("--blowup-factor", type=float, default=5.0, help="Warn when tree/DAG ratio grows by >= factor (default: 5.0)")
    p_diff.add_argument("--strict", action="store_true", help="Exit with code 1 when verdict is FAIL")
    p_diff.add_argument("--quiet", action="store_true", help="Suppress stdout text report")

    p_bnd = sub.add_parser(
        "boundary",
        help="Compute the execution-to-proof boundary cut from entrypoint def(s) to verified theorems.",
    )
    p_bnd.add_argument("modules", nargs="+", help="Root Lean module names to audit")
    p_bnd.add_argument("--project", default=".", help="Path to compiled Lean 4 project (default: .)")
    p_bnd.add_argument("--entry", nargs="+", default=None, help="Execution entrypoint def(s) (defaults to `main`)")
    p_bnd.add_argument("--no-lake", action="store_true", help="Invoke `lean` directly instead of `lake env lean`")
    p_bnd.add_argument("--lean-path", default=None, help="Optional LEAN_PATH override when using --no-lake")
    p_bnd.add_argument("--semantic", action="store_true", help="Also run MetaM semantic vacuity/tautology filtering on covering theorems")
    p_bnd.add_argument("--strict-boundary", action="store_true", help="Treat uncovered exec defs & disconnected specs as FAIL")
    p_bnd.add_argument("--strict", action="store_true", help="Exit with code 1 when boundary verdict is FAIL")
    p_bnd.add_argument("--json", default=None, help="Write boundary cut JSON to path")
    p_bnd.add_argument("--markdown", default=None, help="Write Markdown boundary summary to path")
    p_bnd.add_argument("--quiet", action="store_true", help="Suppress stdout report")

    return parser


def main(argv: list[str] | None = None) -> None:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.command == "run":
        code = run_export_and_audit(args)
    elif args.command == "boundary":
        code = run_boundary_cmd(args)
    elif args.command == "weaken":
        project_dir = Path(args.project).resolve()
        res = run_weaken(
            exporter=exporter_path(),
            project_dir=project_dir,
            modules=args.modules,
            apply=args.apply,
            max_waves=args.max_waves,
            no_lake=args.no_lake,
            lean_path=args.lean_path,
        )
        code = 0 if (not args.apply or res.get("fixed_point")) else 1
    elif args.command == "diff":
        d = compare_certificates(
            base_path=args.base_cert,
            head_path=args.head_cert,
            allow_type_change=args.allow_type_change,
            allow_removed=args.allow_removed,
            allow_bv_decide=args.allow_bv_decide,
            blowup_factor=args.blowup_factor,
        )
        if not args.quiet:
            print_diff_report(d)
        if args.markdown:
            md = build_diff_markdown(d)
            Path(args.markdown).parent.mkdir(parents=True, exist_ok=True)
            Path(args.markdown).write_text(md, encoding="utf-8")
        code = 1 if (args.strict and d["verdict"] == "FAIL") else 0
    else:
        code = emit_report(
            jsonl_path=args.jsonl_path,
            label=args.label,
            cert_path=args.cert,
            md_path=args.markdown,
            strict=args.strict,
            include_aux=args.include_aux,
            allow_bv_decide=args.allow_bv_decide,
            allow_native_decide=args.allow_native_decide,
            entries=args.entry,
            strict_boundary=args.strict_boundary,
            quiet=args.quiet,
        )
    sys.exit(code)


if __name__ == "__main__":
    main()
