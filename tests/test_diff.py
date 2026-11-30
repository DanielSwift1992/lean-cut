import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from lean_cut.diff import compare_certificates

BASE_SRC = """\
def IsSafe (n : Nat) : Prop := n > 10

theorem thm_renamed (n : Nat) (h : n > 10) : n > 5 := by
  omega

theorem thm_tampered (n : Nat) (h : n > 10) : n > 5 := by
  omega

theorem thm_spec_helper (n : Nat) (h : IsSafe n) : n > 5 := by
  unfold IsSafe at h; omega

theorem thm_deleted (n : Nat) : n + 0 = n := rfl
"""

# Head:
# - thm_renamed: only renames `n -> k` and `h -> hk` (alpha-equivalent: MUST PASS!)
# - thm_tampered: weakens conclusion `n > 5` -> `n > 0` (STATEMENT-CHANGED!)
# - thm_spec_helper: unchanged signature, but `IsSafe` body silently changed (SPEC-DEF-CHANGED!)
# - thm_deleted: removed (THEOREM-REMOVED!)
HEAD_SRC = """\
def IsSafe (n : Nat) : Prop := n > 20

theorem thm_renamed (k : Nat) (hk : k > 10) : k > 5 := by
  omega

theorem thm_tampered (n : Nat) (h : n > 10) : n > 0 := by
  omega

theorem thm_spec_helper (n : Nat) (h : IsSafe n) : n > 5 := by
  unfold IsSafe at h; omega
"""


def _compile_and_cert(td_path: Path, mod_name: str, src: str, cert_out: Path) -> None:
    lean_file = td_path / f"{mod_name}.lean"
    olean_file = td_path / f"{mod_name}.olean"
    lean_file.write_text(src, encoding="utf-8")
    comp = subprocess.run(
        ["lean", "-o", str(olean_file), str(lean_file)],
        cwd=str(td_path),
        capture_output=True,
        text=True,
    )
    assert comp.returncode == 0, comp.stderr + comp.stdout
    libdir = subprocess.check_output(["lean", "--print-libdir"], text=True).strip()
    env = os.environ.copy()
    env["PYTHONPATH"] = str(SRC_DIR)
    proc = subprocess.run(
        [
            sys.executable,
            "-m",
            "lean_cut",
            "run",
            "--project",
            str(td_path),
            "--no-lake",
            "--lean-path",
            f"{td_path}:{libdir}",
            "--cert",
            str(cert_out),
            "--quiet",
            mod_name,
        ],
        env=env,
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, proc.stderr + proc.stdout


class TestCutDiff(unittest.TestCase):
    def test_statement_tampering_spec_drift_and_alpha_invariance(self):
        with tempfile.TemporaryDirectory(prefix="lean_cut_diff_base_") as td_b, \
             tempfile.TemporaryDirectory(prefix="lean_cut_diff_head_") as td_h:
            base_cert = Path(td_b) / "base.json"
            head_cert = Path(td_h) / "head.json"
            _compile_and_cert(Path(td_b), "SpecMod", BASE_SRC, base_cert)
            _compile_and_cert(Path(td_h), "SpecMod", HEAD_SRC, head_cert)

            d = compare_certificates(str(base_cert), str(head_cert))
            self.assertEqual(d["verdict"], "FAIL")

            reg_map = {}
            for tag, detail in d["regressions"]:
                reg_map.setdefault(tag, []).append(detail)

            # Alpha-renamed theorem MUST NOT trigger STATEMENT-CHANGED!
            all_reg_text = " ".join(detail for _, detail in d["regressions"])
            self.assertNotIn("thm_renamed", all_reg_text)

            # Tampered statement MUST trigger STATEMENT-CHANGED
            self.assertTrue(any("thm_tampered" in x for x in reg_map.get("STATEMENT-CHANGED", [])))

            # Altered helper def MUST trigger SPEC-DEF-CHANGED on thm_spec_helper
            self.assertTrue(any("thm_spec_helper" in x for x in reg_map.get("SPEC-DEF-CHANGED", [])))

            # Deleted theorem MUST trigger THEOREM-REMOVED
            self.assertIn("thm_deleted", reg_map.get("THEOREM-REMOVED", []))


if __name__ == "__main__":
    unittest.main()
