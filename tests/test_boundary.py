import json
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


SPLIT_WORLD_LEAN = """\
namespace SplitWorld

def evalSpec (x : Nat) : Nat := x + 1
def evalFast (x : Nat) : Nat := x + 2
def parseInput (s : String) : Nat := s.length

def fastWireImpl (_n : Nat) : Bool := false

@[implemented_by fastWireImpl]
def wireCheck (n : Nat) : Bool := n > 0

partial def loopHelper (n : Nat) : Nat :=
  if n == 0 then 0 else loopHelper (n - 1)

def main (s : String) : Nat :=
  let n := parseInput s
  if wireCheck n then evalFast (loopHelper n) else 0

-- 100% clean theorem, but proves properties of `evalSpec`, NOT `evalFast`!
theorem evalSpec_pos (x : Nat) : evalSpec x > 0 := by
  simp [evalSpec]

-- Adversarial fake-coverage attempt: syntactic self-identity MUST NOT credit `evalFast`!
theorem evalFast_fake_rfl (x : Nat) : evalFast x = evalFast x := rfl

end SplitWorld
"""

CONNECTED_WORLD_LEAN = """\
namespace ConnectedWorld

def parseInput (s : String) : Nat := s.length
def evalSpec (x : Nat) : Nat := x + 1

def ValidOut (x : Nat) : Prop := evalSpec x > 0

def main (s : String) : Nat :=
  evalSpec (parseInput s)

-- Covers `evalSpec` through a Prop wrapper `ValidOut`
theorem evalSpec_valid (x : Nat) : ValidOut x := by
  simp [ValidOut, evalSpec]

end ConnectedWorld
"""


def _compile_and_boundary(td_path: Path, mod_name: str, src: str, entry: str) -> tuple[int, dict]:
    mod_file = td_path / f"{mod_name}.lean"
    olean = td_path / f"{mod_name}.olean"
    out_json = td_path / f"{mod_name}_boundary.json"
    mod_file.write_text(src, encoding="utf-8")

    comp = subprocess.run(
        ["lean", "-o", str(olean), str(mod_file)],
        cwd=str(td_path),
        capture_output=True,
        text=True,
    )
    assert comp.returncode == 0, f"lean compile failed:\n{comp.stderr}\n{comp.stdout}"

    libdir = subprocess.check_output(["lean", "--print-libdir"], text=True).strip()
    lean_path = f"{td_path}:{libdir}"
    env = os.environ.copy()
    env["PYTHONPATH"] = str(SRC_DIR)

    proc = subprocess.run(
        [
            sys.executable,
            "-m",
            "lean_cut",
            "boundary",
            "--project",
            str(td_path),
            "--no-lake",
            "--lean-path",
            lean_path,
            "--entry",
            entry,
            "--json",
            str(out_json),
            "--strict",
            mod_name,
        ],
        env=env,
        capture_output=True,
        text=True,
    )
    return proc.returncode, json.loads(out_json.read_text(encoding="utf-8"))


class TestBoundaryCut(unittest.TestCase):
    def test_split_vs_connected_execution_boundary(self):
        with tempfile.TemporaryDirectory(prefix="lean_cut_boundary_test_") as td:
            td_path = Path(td)

            # 1. Disconnected spec + runtime trust escapes MUST FAIL
            rc_split, b_split = _compile_and_boundary(
                td_path, "SplitWorld", SPLIT_WORLD_LEAN, "SplitWorld.main"
            )
            self.assertEqual(rc_split, 1)
            self.assertEqual(b_split["verdict"], "FAIL")

            escapes = {x["def"]: x["reasons"] for x in b_split["trust_escapes"]}
            self.assertIn("SplitWorld.wireCheck", escapes)
            self.assertIn("@[implemented_by]", escapes["SplitWorld.wireCheck"])
            self.assertIn("SplitWorld.loopHelper", escapes)
            self.assertIn("opaque/partial", escapes["SplitWorld.loopHelper"])

            uncovered = {x["def"] for x in b_split["uncovered_defs"]}
            self.assertIn("SplitWorld.evalFast", uncovered)
            self.assertIn("SplitWorld.parseInput", uncovered)

            disconn = {x["theorem"]: x["unreachable_defs"] for x in b_split["disconnected_specs"]}
            self.assertIn("SplitWorld.evalSpec_pos", disconn)
            self.assertEqual(disconn["SplitWorld.evalSpec_pos"], ["SplitWorld.evalSpec"])

            # 2. Connected execution path with explicit named parser premise
            rc_conn, b_conn = _compile_and_boundary(
                td_path, "ConnectedWorld", CONNECTED_WORLD_LEAN, "ConnectedWorld.main"
            )
            self.assertEqual(rc_conn, 0)
            self.assertEqual(b_conn["verdict"], "WARN")
            self.assertEqual(b_conn["trust_escapes"], [])
            self.assertEqual(b_conn["disconnected_specs"], [])
            verified = {x["def"] for x in b_conn["verified_defs"]}
            self.assertIn("ConnectedWorld.evalSpec", verified)
            uncov_conn = {x["def"] for x in b_conn["uncovered_defs"]}
            self.assertIn("ConnectedWorld.parseInput", uncov_conn)

            # 3. Verify `lean-cut diff` blocks NEW-EXEC-TRUST-ESCAPE & warns on coverage drop
            from lean_cut.diff import compare_certificates
            base_cert = td_path / "base_b.json"
            head_cert = td_path / "head_b.json"
            base_cert.write_text(json.dumps({"boundary": b_conn}), encoding="utf-8")
            head_cert.write_text(json.dumps({"boundary": b_split}), encoding="utf-8")
            d = compare_certificates(str(base_cert), str(head_cert))
            self.assertEqual(d["verdict"], "FAIL")
            reg_tags = {t for t, _ in d["regressions"]}
            warn_tags = {t for t, _ in d["warnings"]}
            self.assertIn("NEW-EXEC-TRUST-ESCAPE", reg_tags)
            self.assertIn("NEW-DISCONNECTED-SPEC", warn_tags)
            self.assertIn("BOUNDARY-COVERAGE-DROP", warn_tags)


if __name__ == "__main__":
    unittest.main()
