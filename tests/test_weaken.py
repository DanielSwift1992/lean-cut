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

from lean_cut.cli import exporter_path
from lean_cut.weaken import run_weaken

CHAIN_LEAN = """\
class DummyLaw (α : Type) : Prop where
  ok : True

theorem lemma_base {α : Type} [DummyLaw α] (x : α) : x = x := rfl

theorem lemma_mid {α : Type} [DummyLaw α] (x : α) : x = x :=
  lemma_base x

theorem lemma_top {α : Type} [DummyLaw α] (x : α) : x = x :=
  lemma_mid x

-- Genuine user of DummyLaw: must NOT be weakened
theorem lemma_real {α : Type} [DummyLaw α] : True :=
  DummyLaw.ok (α := α)

-- Typeclass instance using [DummyLaw α] as a search guard: must NOT be weakened
class GuardedProp (α : Type) : Prop where
  ok : True

instance instGuarded {α : Type} [DummyLaw α] : GuardedProp α := ⟨trivial⟩
"""


class TestWeakenFixpoint(unittest.TestCase):
    def test_transitive_three_wave_fixpoint(self):
        with tempfile.TemporaryDirectory(prefix="lean_cut_weaken_test_") as td:
            td_path = Path(td)
            mod_file = td_path / "Chain.lean"
            olean_file = td_path / "Chain.olean"
            mod_file.write_text(CHAIN_LEAN, encoding="utf-8")

            comp = subprocess.run(
                ["lean", "-o", str(olean_file), str(mod_file)],
                cwd=str(td_path),
                capture_output=True,
                text=True,
            )
            self.assertEqual(comp.returncode, 0, comp.stderr + comp.stdout)

            libdir = subprocess.check_output(["lean", "--print-libdir"], text=True).strip()
            lean_path = f"{td_path}:{libdir}"

            # 1. Dry run reports wave 1 candidate AND predicts the 2 transitive cascade candidates
            dry = run_weaken(
                exporter=exporter_path(),
                project_dir=td_path,
                modules=["Chain"],
                apply=False,
                no_lake=True,
                lean_path=lean_path,
            )
            self.assertEqual(dry["candidates"], 1)
            self.assertEqual(dry["transitive_candidates"], 2)
            self.assertEqual(mod_file.read_text(encoding="utf-8"), CHAIN_LEAN)

            # 2. Apply mode weakens all 3 transitive lemmas across 3 waves to exact fixpoint
            res = run_weaken(
                exporter=exporter_path(),
                project_dir=td_path,
                modules=["Chain"],
                apply=True,
                max_waves=6,
                no_lake=True,
                lean_path=lean_path,
            )
            self.assertTrue(res["fixed_point"])
            self.assertEqual(res["waves"], 3)
            self.assertEqual(res["total_removed"], 3)

            final_src = mod_file.read_text(encoding="utf-8")
            self.assertIn("theorem lemma_base {α : Type} (x : α)", final_src)
            self.assertIn("theorem lemma_mid {α : Type} (x : α)", final_src)
            self.assertIn("theorem lemma_top {α : Type} (x : α)", final_src)
            # Genuine user MUST retain [DummyLaw α]
            self.assertIn("theorem lemma_real {α : Type} [DummyLaw α]", final_src)
            # Instance search guard MUST remain untouched
            self.assertIn("instance instGuarded {α : Type} [DummyLaw α]", final_src)


if __name__ == "__main__":
    unittest.main()
