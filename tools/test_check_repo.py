"""Regression tests for collection discovery, evidence links and source precision."""
import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import check_repo

PAPER = check_repo.ROOT / "papers/nature/s41586-026-11487-3"


class RepositoryTests(unittest.TestCase):
    def test_collection_discovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools").mkdir()
            for name in ("tools/check_repo.py", "lean-toolchain", "lakefile.toml"):
                shutil.copyfile(check_repo.ROOT / name, root / name)

            def check(count):
                result = subprocess.run([sys.executable, "tools/check_repo.py"], cwd=root,
                                        text=True, capture_output=True)
                self.assertEqual(result.returncode, 0 if count else 1, result.stderr + result.stdout)
                self.assertIn(f"check_repo: {count} papers", result.stdout)
                if not count:
                    self.assertIn("ERROR: no papers", result.stdout)

            arxiv = root / "papers/arxiv"
            arxiv.mkdir(parents=True)
            check(0)
            shutil.copytree(PAPER, root / "papers/nature" / PAPER.name)
            check(1)  # Empty arXiv collection
            arxiv.rmdir()
            check(1)  # No arXiv directory

    def test_evidence_links(self):
        links = re.findall(r"\]\(([^)]+\.log)\)", (PAPER / "README.md").read_text())
        self.assertEqual(set(links), {"theorem-axioms.log", "axiom-audit.log", "replay.log"})
        for link in links:
            self.assertTrue((PAPER / link).read_text().strip(), link)


class PrecisionTests(unittest.TestCase):
    def setUp(self):
        src = PAPER / "source"
        self.metrics = json.loads((src / "metrics.json").read_text())
        self.ectl = self.metrics["targets"]["T4_device_metrics"]["unpackaged_ectl"]
        self.lean = (PAPER / "lean/NatureLasers.lean").read_text()
        self.flow = (src / "paper_text_flow.txt").read_text()
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.src = Path(temp.name)

    def check(self, flow):
        (self.src / "paper_text_flow.txt").write_text(flow)
        check_repo.check_laser_precision(self.src, self.metrics, self.lean)

    def test_range_separators(self):
        for mark in ("-", "–"):
            self.ectl["flw_hz_abstract"] = f"1.7{mark}10.5"
            self.ectl["flw_hz_body"] = f"1.65{mark}10.48"
            for printed in ("-", "–"):
                with self.subTest(metrics=mark, source=printed):
                    self.check(self.flow.replace("1.7–10.5", f"1.7{printed}10.5"))

    def test_reject_changed_or_malformed_range(self):
        for raw in ("1.7–10.4", "1.7--10.5", "1.7", "1.7–10.5–11"):
            self.ectl["flw_hz_abstract"] = raw
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                self.check(self.flow)

    def test_reject_partial_numeric_match(self):
        with self.assertRaises(ValueError):
            self.check(self.flow.replace("1.7–10.5", "11.7–10.5"))

    def test_every_report_assignment_is_checked(self):
        original = self.lean
        start = original.index("def reported : Report where")
        end = original.index("def pdfSha256", start)
        fields = re.findall(r"^  (\w+) := .+$", original[start:end], re.M)
        self.assertEqual(len(set(fields)), 29)
        for name in fields:
            with self.subTest(field=name), self.assertRaisesRegex(ValueError, name):
                self.lean = original.replace(f"  {name} := ", f"  {name} := 0 -- ")
                self.check(self.flow)

    def test_report_coverage(self):
        self.lean = self.lean.replace("structure Report where", "structure Report where\n  extra : ℚ")
        with self.assertRaisesRegex(ValueError, "coverage"):
            self.check(self.flow)

    def test_report_source_changes(self):
        for text, field in (("1,540 nm, representing", "ilwSampleNmHz"),
                            ("1,550 nm, providing", "vernierQAtNm"),
                            ("0.14–0.53 MHz", "slopesMHzPerV"),
                            ("25-µm centre-to-centre", "spacingUm"),
                            ("2 kHz and 50 kHz offset", "trnBandHz")):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, field):
                self.check(self.flow.replace(text, "changed"))

    def test_report_json_changes(self):
        targets = self.metrics["targets"]
        device = targets["T4_device_metrics"]
        for obj, key, bad, field in (
            (device["coil_4m"], "loaded_Q", 2800000, "coilQ"),
            (device["packaged_hybrid_ectl"], "flw_hz", 6.7, "packagedFlwHz"),
            (device["vernier_rings"], "at_wavelength_nm", 1532, "vernierQAtNm"),
            (targets["T3_thermal_decorrelation"], "nu_c_hz_approx", 836, "crossoverHz"),
            (targets["T2_flw_and_noise_suppression"], "ectl_trn_approach", None, "noise"),
        ):
            old = obj[key]
            obj[key] = bad
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                self.check(self.flow)
            obj[key] = old


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.paper = Path(temp.name) / PAPER.name
        self.paper.mkdir()
        (self.paper / "source").symlink_to(PAPER / "source", target_is_directory=True)
        for name in ("theorem-axioms.log", "replay.log"):
            shutil.copyfile(PAPER / name, self.paper / name)
        self.path = self.paper / "formalization_receipt.json"
        self.original = (PAPER / self.path.name).read_text()
        self.names = re.findall(r"^theorem (\w+)", (PAPER / "lean/NatureLasers.lean").read_text(), re.M)

    def test_receipt_mutations(self):
        first = "NatureLasers." + self.names[0]
        for key, value in (
            ("pdf_sha256", "0" * 64),
            ("metrics_sha256", "0" * 64),
            ("theorems", {}),
            ("library", "Other"),
            ("doi", "10.1038/other"),
        ):
            data = json.loads(self.original)
            data[key] = value
            self.path.write_text(json.dumps(data))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "receipt"):
                check_repo.check_laser_receipt(self.paper, self.names)
        for axioms in (["sorryAx"], ["propext", "propext"], ["propext"]):
            data = json.loads(self.original)
            data["theorems"][first] = axioms
            self.path.write_text(json.dumps(data))
            with self.subTest(axioms=axioms), self.assertRaisesRegex(ValueError, "receipt"):
                check_repo.check_laser_receipt(self.paper, self.names)

    def test_duplicate_theorem(self):
        self.path.write_text(self.original.replace(
            '"theorems": {', '"theorems": {"NatureLasers.area_antitone": [],', 1))
        with self.assertRaisesRegex(ValueError, "duplicate receipt key"):
            check_repo.check_laser_receipt(self.paper, self.names)

    def test_missing_or_repeated_log_entries(self):
        self.path.write_text(self.original)
        check_repo.check_laser_receipt(self.paper, self.names)
        for name in ("theorem-axioms.log", "replay.log"):
            path = self.paper / name
            text = path.read_text()
            first, rest = text.split("\n", 1)
            for changed in (rest, first + "\n" + text):
                path.write_text(changed)
                with self.subTest(log=name), self.assertRaisesRegex(ValueError, "receipt"):
                    check_repo.check_laser_receipt(self.paper, self.names)
            path.write_text(text)
