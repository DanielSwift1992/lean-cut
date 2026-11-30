#!/usr/bin/env python3
"""Iterative fixpoint auto-weakener (`lean-cut weaken`).

Removes unused `Prop`-typed typeclass instances (e.g. `[StrictLT α]`, `[LawfulBEq α]`)
across Lean 4 source files in transitive waves until a fixpoint is reached, verifying
each wave with `lake build` (or `lean -o` when `--no-lake`) and rolling back cleanly
if any edit fails to compile.
"""
import os
import re
import subprocess
import tempfile
from pathlib import Path

from lean_cut.auditor import analyze


def _resolve_module_file(project_dir: Path, module_name: str) -> Path | None:
    rel = Path(*module_name.split(".")).with_suffix(".lean")
    cand = project_dir / rel
    if cand.exists():
        return cand
    return None


def _short_class_variants(class_full: str) -> list[str]:
    """Return candidate class name spellings from most-qualified to short name."""
    parts = class_full.split(".")
    variants = []
    for i in range(len(parts)):
        variants.append(".".join(parts[i:]))
    return variants


def _remove_typeclass_from_theorem(
    file_path: Path, thm_full_name: str, class_full_name: str
) -> tuple[bool, int | None, str | None]:
    """Remove one unused `[Class ...]` binder from a theorem declaration in `file_path`.

    Returns `(changed, line_no_1based, removed_text)`.
    """
    short_thm = thm_full_name.split(".")[-1]
    lines = file_path.read_text(encoding="utf-8").splitlines(keepends=True)
    decl_pat = re.compile(rf"\b(?:theorem|lemma)\s+{re.escape(short_thm)}(?:\b|(?=[\s{{(\[:]))")

    variants = _short_class_variants(class_full_name)
    # Match either inline ` [Class ...]` or standalone indented line `  [Class ...]\n`
    cls_alt = "|".join(re.escape(v) for v in variants)
    inline_pat = re.compile(rf" \[(?:{cls_alt})(?:\s+[^\]]+)?\]")
    line_only_pat = re.compile(rf"^[ \t]*\[(?:{cls_alt})(?:\s+[^\]]+)?\][ \t]*\r?\n$")

    for i, line in enumerate(lines):
        if decl_pat.search(line):
            # Search within the signature header (stop at `:=` or after 12 lines)
            for j in range(i, min(i + 12, len(lines))):
                if line_only_pat.match(lines[j]):
                    removed = lines[j].strip()
                    del lines[j]
                    file_path.write_text("".join(lines), encoding="utf-8")
                    return True, j + 1, removed
                m = inline_pat.search(lines[j])
                if m:
                    removed = m.group(0).strip()
                    lines[j] = lines[j][: m.start()] + lines[j][m.end() :]
                    file_path.write_text("".join(lines), encoding="utf-8")
                    return True, j + 1, removed
                if ":=" in lines[j]:
                    break
            break
    return False, None, None


def _run_export(
    exporter: Path,
    project_dir: Path,
    modules: list[str],
    use_lake: bool,
    lean_path: str | None,
) -> Path:
    cmd = (
        ["lake", "env", "lean", "--run", str(exporter), "--no-semantic", *modules]
        if use_lake
        else ["lean", "--run", str(exporter), "--no-semantic", *modules]
    )
    env = os.environ.copy()
    if lean_path:
        env["LEAN_PATH"] = lean_path
    tmp = tempfile.NamedTemporaryFile(prefix="lean_cut_weaken_", suffix=".jsonl", delete=False)
    jsonl_path = Path(tmp.name)
    tmp.close()
    with open(jsonl_path, "w", encoding="utf-8") as out_f:
        proc = subprocess.run(
            cmd, cwd=str(project_dir), env=env, stdout=out_f, stderr=subprocess.PIPE, text=True
        )
    if proc.returncode != 0:
        err_msg = proc.stderr.strip()
        jsonl_path.unlink(missing_ok=True)
        raise RuntimeError(f"Kernel export failed (exit {proc.returncode}): {err_msg}")
    return jsonl_path


def _rebuild_modules(
    project_dir: Path,
    modules: list[str],
    use_lake: bool,
    lean_path: str | None,
) -> tuple[bool, str]:
    env = os.environ.copy()
    if lean_path:
        env["LEAN_PATH"] = lean_path
    if use_lake:
        proc = subprocess.run(
            ["lake", "build", *modules],
            cwd=str(project_dir),
            env=env,
            capture_output=True,
            text=True,
        )
        return proc.returncode == 0, (proc.stderr + proc.stdout).strip()
    else:
        # Rebuild each module directly via `lean -o <mod>.olean <mod>.lean` in order
        for mod in modules:
            f = _resolve_module_file(project_dir, mod)
            if f is None:
                return False, f"Module file not found for {mod}"
            olean = f.with_suffix(".olean")
            proc = subprocess.run(
                ["lean", "-o", str(olean), str(f)],
                cwd=str(project_dir),
                env=env,
                capture_output=True,
                text=True,
            )
            if proc.returncode != 0:
                return False, (proc.stderr + proc.stdout).strip()
        return True, ""


def run_weaken(
    exporter: Path,
    project_dir: Path,
    modules: list[str],
    apply: bool = False,
    max_waves: int = 10,
    no_lake: bool = False,
    lean_path: str | None = None,
) -> dict:
    has_lakefile = (project_dir / "lakefile.lean").exists() or (project_dir / "lakefile.toml").exists()
    use_lake = (not no_lake) and has_lakefile

    total_removed = 0
    waves_summary = []
    touched_files: set[Path] = set()

    for wave in range(1, max_waves + 1):
        jsonl_path = _run_export(exporter, project_dir, modules, use_lake, lean_path)
        try:
            res = analyze(str(jsonl_path), f"wave-{wave}")
        finally:
            jsonl_path.unlink(missing_ok=True)

        skipped_instances = len(res["level2"].get("unused_instance_prop", []))
        if wave == 1 and skipped_instances:
            print(
                f"[weaken] Skipped {skipped_instances} `instance` declaration(s) with unused Prop typeclasses (potential typeclass search guards)."
            )

        candidates = []
        for up_list, thm in res["level2"]["unused_implicit_prop"]:
            for item in up_list:
                if item.startswith("[") and item.endswith("]"):
                    cls_name = item[1:-1]
                    candidates.append((thm["module"], thm["name"], cls_name))

        if not candidates:
            print(f"[weaken] Wave {wave}: 0 unused Prop typeclass binders remaining — fixed point reached!")
            break

        if not apply:
            trans_cands = []
            for entries, thm in res["level2"].get("transitive_unused_implicit_prop", []):
                for e in entries:
                    btxt = e["binder"]
                    if btxt.startswith("[") and btxt.endswith("]"):
                        trans_cands.append((thm["module"], thm["name"], btxt[1:-1], e["via"]))
            print(f"[weaken --dry-run] Found {len(candidates)} wave-1 removable Prop typeclass binder(s):")
            for mod, thm_name, cls_name in candidates:
                f = _resolve_module_file(project_dir, mod)
                loc = str(f.relative_to(project_dir)) if f else mod
                print(f"  - {loc} :: {thm_name}  remove [{cls_name}]")
            if trans_cands:
                print(
                    f"[weaken --dry-run] Plus {len(trans_cands)} predicted transitive cascade candidate(s) (total {len(candidates) + len(trans_cands)}):"
                )
                for mod, thm_name, cls_name, via in trans_cands:
                    f = _resolve_module_file(project_dir, mod)
                    loc = str(f.relative_to(project_dir)) if f else mod
                    print(f"  ~ (cascade) {loc} :: {thm_name}  remove [{cls_name}]  via {via}")
            return {
                "applied": False,
                "waves": 0,
                "candidates": len(candidates),
                "transitive_candidates": len(trans_cands),
                "total_removed": 0,
                "fixed_point": False,
            }

        # Snapshot files before mutating so we can roll back cleanly on build failure
        backups: dict[Path, str] = {}
        wave_edits = []
        for mod, thm_name, cls_name in candidates:
            f = _resolve_module_file(project_dir, mod)
            if f is None:
                continue
            if f not in backups:
                backups[f] = f.read_text(encoding="utf-8")
            ok, line_no, removed_txt = _remove_typeclass_from_theorem(f, thm_name, cls_name)
            if ok:
                wave_edits.append((f, line_no, thm_name, removed_txt))

        if not wave_edits:
            print(
                f"[weaken] Wave {wave}: {len(candidates)} candidate(s) found, but none matched editable source signatures — stopping."
            )
            break

        print(f"[weaken] Wave {wave}: removing {len(wave_edits)} unused typeclass binder(s) and rebuilding...")
        build_ok, build_log = _rebuild_modules(project_dir, modules, use_lake, lean_path)
        if not build_ok:
            print(f"[weaken] Wave {wave} rebuild FAILED — rolling back {len(backups)} file(s).")
            for f, orig in backups.items():
                f.write_text(orig, encoding="utf-8")
            print(build_log[-1000:])
            return {
                "applied": True,
                "waves": wave - 1,
                "total_removed": total_removed,
                "fixed_point": False,
                "rollback_wave": wave,
            }

        for f, line_no, thm_name, removed_txt in wave_edits:
            touched_files.add(f)
            print(f"    - {f.relative_to(project_dir)}:{line_no} ({thm_name}): removed {removed_txt}")
        total_removed += len(wave_edits)
        waves_summary.append({"wave": wave, "removed": len(wave_edits)})

    print(
        f"\n[weaken] Done: {total_removed} theorem(s) weakened across {len(touched_files)} file(s) in {len(waves_summary)} wave(s)."
    )
    return {
        "applied": True,
        "waves": len(waves_summary),
        "wave_details": waves_summary,
        "total_removed": total_removed,
        "files_touched": sorted(str(f.relative_to(project_dir)) for f in touched_files),
        "fixed_point": True,
    }
