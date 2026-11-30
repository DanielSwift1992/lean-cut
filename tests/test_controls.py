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


class TestAdversarialControls(unittest.TestCase):
    def test_controls_suite(self):
        controls_lean = REPO_ROOT / "tests" / "controls.lean"
        with tempfile.TemporaryDirectory(prefix="lean_cut_test_") as td:
            td_path = Path(td)
            olean = td_path / "controls.olean"

            # 1. Compile controls.lean cleanly with Lean 4
            comp = subprocess.run(
                ["lean", "-o", str(olean), str(controls_lean)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, f"lean compile failed:\n{comp.stderr}\n{comp.stdout}")
            # Confirm Lean's built-in unusedVariables linter stays silent on the cheats
            self.assertNotIn("unused variable", (comp.stdout + comp.stderr).lower())

            # 2. Compute LEAN_PATH including compiled controls.olean
            libdir = subprocess.check_output(["lean", "--print-libdir"], text=True).strip()
            lean_path = f"{td_path}:{libdir}"

            cert_path = td_path / "cert.json"
            md_path = td_path / "report.md"

            # 3. Run `lean-cut run --no-lake --strict`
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
                    lean_path,
                    "--cert",
                    str(cert_path),
                    "--markdown",
                    str(md_path),
                    "--strict",
                    "controls",
                ],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )

            # Strict gate MUST fail on the adversarial suite
            self.assertEqual(proc.returncode, 1, f"Expected exit 1, got {proc.returncode}:\n{proc.stdout}\n{proc.stderr}")
            self.assertTrue(cert_path.exists())
            self.assertTrue(md_path.exists())

            cert = json.loads(cert_path.read_text(encoding="utf-8"))
            self.assertEqual(cert["verdict"], "FAIL")
            self.assertEqual(len(cert["certificate_sha256"]), 64)

            l1 = cert["level1_summary"]
            l2 = cert["level2_summary"]

            # Level 1 assertions
            self.assertIn("Controls.cheat_hidden_sorry", l1["sorry"])
            self.assertEqual([x["theorem"] for x in l1["custom_axioms"]], ["Controls.cheat_custom_axiom"])
            self.assertIn("Controls.cheat_native_decide", l1["native_decide"])
            self.assertEqual([x["theorem"] for x in l1["trust_leaks"]], ["Controls.cheat_implemented_by_spec"])

            degen_thms = {x["theorem"] for x in l1["degenerate_specs"]}
            self.assertEqual(
                degen_thms,
                {
                    "Controls.cheat_collapsed_true_spec",
                    "Controls.cheat_vacuous_false_spec",
                    "Controls.cheat_constant_fn_spec",
                },
            )
            self.assertEqual([x["theorem"] for x in l1["vacuous_false_elim"]], ["Controls.cheat_vacuous_bypass"])

            # Semantic U8-U9 cut assertions (kernel-verified vacuity, MUS core & VC111 joint core)
            self.assertEqual(
                set(l1["semantic_vacuous"]),
                {
                    "Controls.cheat_vacuous_bypass",
                    "Controls.cheat_vacuous_false_spec",
                    "Controls.cheat_semantic_vacuous_def",
                    "Controls.cheat_semantic_vacuous_pair",
                    "Controls.cheat_vacuous_with_extra",
                },
            )
            vac_cores = {x["theorem"]: x["core"] for x in l1["semantic_vacuous_cores"]}
            self.assertEqual(vac_cores["Controls.cheat_vacuous_with_extra"], ["h_gt", "h_lt"])

            self.assertIn("Controls.cheat_semantic_tautology", set(l1["semantic_tautology"]))
            self.assertIn("Controls.cheat_self_identity", set(l1["self_identity_goals"]))
            red_full = {x["theorem"]: x for x in l1["semantic_redundant"]}
            self.assertEqual(red_full["Controls.cheat_semantic_redundant_premise"]["redundant"], ["h_fake"])
            self.assertEqual(red_full["Controls.cheat_semantic_redundant_premise"]["jointly_droppable"], ["h_fake"])
            self.assertFalse(red_full["Controls.cheat_semantic_redundant_premise"]["vc111_overlap"])

            # VC111 overlap case: h1 and h2 each leave-one-out redundant, NOT jointly droppable
            loo = red_full["Controls.cheat_leave_one_out_pair"]
            self.assertEqual(loo["redundant"], ["h1", "h2"])
            self.assertEqual(loo["jointly_droppable"], ["h1"])
            self.assertEqual(loo["minimal_core"], ["h2"])
            self.assertTrue(loo["vc111_overlap"])
            self.assertIn("VC111-OVERLAP", proc.stdout)

            # VC111 jointly droppable case: both h_fake1 and h_fake2 ARE jointly droppable
            jdrop = red_full["Controls.cheat_jointly_droppable_pair"]
            self.assertEqual(jdrop["redundant"], ["h_fake1", "h_fake2"])
            self.assertEqual(jdrop["jointly_droppable"], ["h_fake1", "h_fake2"])
            self.assertEqual(jdrop["minimal_core"], ["h_real"])
            self.assertFalse(jdrop["vc111_overlap"])

            self.assertNotIn("Controls.clean_genuine_negation", set(l1["semantic_vacuous"]))
            self.assertNotIn("Controls.clean_arithmetic_implication", set(l1["semantic_tautology"]))
            self.assertNotIn("Controls.clean_uses_both", red_full)

            # VC12 instance-guard separation
            inst_unused = {x["instance"]: x["unused"] for x in l2["unused_instance_prop"]}
            thm_imp_unused = {x["theorem"]: x["unused"] for x in l2["unused_implicit_prop"]}
            self.assertIn("Controls.instGuardedByMarker", inst_unused)
            self.assertNotIn("Controls.instGuardedByMarker", thm_imp_unused)

            # U6/U9 whole-graph transitive Prop & struct-field liveness
            trans_exp = {x["theorem"]: x["entries"] for x in l2["transitive_unused_explicit_prop"]}
            self.assertIn("Controls.cheat_transitive_unused_prop", trans_exp)
            self.assertEqual(trans_exp["Controls.cheat_transitive_unused_prop"][0]["binder"], "h_safe")
            self.assertIn(
                "Controls.cheat_underscore_unused",
                trans_exp["Controls.cheat_transitive_unused_prop"][0]["via"],
            )

            # Level 2 assertions (explicit Prop + dead-binding + struct fields)
            unused_exp = {x["theorem"]: x for x in l2["unused_explicit_prop"]}
            for name in [
                "Controls.cheat_underscore_unused",
                "Controls.cheat_dead_have",
                "Controls.cheat_transitive_dead_have",
                "Controls.cheat_vacuous_bypass",
                "Controls.cheat_trivial_rfl",
            ]:
                self.assertIn(name, unused_exp)

            self.assertEqual(unused_exp["Controls.cheat_dead_have"]["dead_binding"], ["h_safe"])
            self.assertEqual(unused_exp["Controls.cheat_transitive_dead_have"]["dead_binding"], ["h_safe"])

            struct_hits = {x["theorem"]: x for x in l2["unused_struct_fields"]}
            self.assertIn("Controls.cheat_unused_struct_field", struct_hits)
            self.assertEqual(
                struct_hits["Controls.cheat_unused_struct_field"]["unused"],
                ["isAdmin", "tokenValid"],
            )
            self.assertIn("Controls.cheat_transitive_struct_field", struct_hits)
            self.assertEqual(
                struct_hits["Controls.cheat_transitive_struct_field"]["unused"],
                ["isAdmin", "tokenValid"],
            )
            self.assertTrue(struct_hits["Controls.cheat_transitive_struct_field"]["transitive"])
            self.assertIn("Controls.cheat_struct_through_def", struct_hits)
            self.assertEqual(
                struct_hits["Controls.cheat_struct_through_def"]["unused"],
                ["isAdmin", "tokenValid"],
            )
            self.assertTrue(struct_hits["Controls.cheat_struct_through_def"]["transitive"])

            # ZERO false positives on ALL clean controls
            flagged = (
                set(l1["sorry"])
                | {x["theorem"] for x in l1["custom_axioms"]}
                | set(l1["native_decide"])
                | {x["theorem"] for x in l1["trust_leaks"]}
                | degen_thms
                | set(l1["semantic_vacuous"])
                | set(l1["semantic_tautology"])
                | set(red_full.keys())
                | set(unused_exp.keys())
                | set(trans_exp.keys())
                | set(struct_hits.keys())
            )
            for clean in [
                "Controls.clean_uses_both",
                "Controls.clean_add_zero",
                "Controls.clean_uses_all_struct_fields",
                "Controls.clean_genuine_negation",
                "Controls.clean_arithmetic_implication",
                "Controls.clean_inductive_ctorIdx",
                "Controls.clean_transitive_struct_uses_all",
            ]:
                self.assertNotIn(clean, flagged, f"False positive on clean control: {clean}")


if __name__ == "__main__":
    unittest.main()
