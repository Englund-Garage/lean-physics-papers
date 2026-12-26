#!/usr/bin/env python3
"""Planted controls and conversion checks for tools/antidrift_adapter.py."""
from __future__ import annotations

import json
import pathlib
import shutil
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import antidrift_adapter as ad  # noqa: E402


def _write(path: pathlib.Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


MINI_YAML = """\
version: "v0.4"
project:
  name: "arxiv-0000.00000"
  lean_library: "MiniPaper"
sources:
  - title: "Mini fixture"
    arxiv: "0000.00000"
    arxiv_version: "v1"
    doi: "10.0000/mini.fixture"
status:
  axioms:
    - "propext"
    - "Classical.choice"
    - "Quot.sound"
  claims:
    - decl_or_module: "mini_id"
      claim: "Eq. (1): identity statement"
      status: "formalized"
fidelity:
  divergences: "See README.md, Formalization Notes"
"""

MINI_LEAN = """\
theorem mini_id (n : Nat) : n = n := rfl
"""


class AdapterTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = pathlib.Path(tempfile.mkdtemp(prefix="antidrift-"))
        self.paper = self.tmp / "papers" / "arxiv" / "0000.00000"
        _write(self.paper / "formalization.yaml", MINI_YAML)
        _write(self.paper / "README.md", "# Mini\n\n## Formalization Notes\n\n- fixture\n")
        _write(self.paper / "lean" / "MiniPaper.lean", MINI_LEAN)

    def tearDown(self) -> None:
        shutil.rmtree(self.tmp, ignore_errors=True)

    def test_existing_formalizations_convert_cleanly(self) -> None:
        manifests = ad.convert_repo(ROOT)
        self.assertGreaterEqual(len(manifests), 5)
        ids = {m["paper_id"] for m in manifests}
        self.assertTrue({"2005.01852", "2206.03670", "2306.09216", "2606.29687", "2009.13029"} <= ids)
        for manifest in manifests:
            ad.validate_manifest(manifest, manifest["paper_id"])
            blob = json.dumps(manifest, ensure_ascii=False)
            self.assertNotIn('"claim":', blob)
            self.assertNotIn('"notes":', blob)
            yaml_text = (ROOT / "papers" / "arxiv" / manifest["paper_id"] / "formalization.yaml").read_text()
            meta = ad.load_yaml(yaml_text)
            for claim in meta["status"]["claims"]:
                text = claim.get("claim")
                if isinstance(text, str) and len(text) > 24:
                    self.assertNotIn(text, blob)

    def test_missing_locator_or_hash_fails(self) -> None:
        bad = MINI_YAML.replace('    arxiv: "0000.00000"\n    arxiv_version: "v1"\n    doi: "10.0000/mini.fixture"\n', "")
        bad = bad.replace('      claim: "Eq. (1): identity statement"\n', '      claim: "identity statement"\n')
        _write(self.paper / "formalization.yaml", bad)
        with self.assertRaises(ad.AdapterError) as ctx:
            ad.convert_paper(self.paper)
        self.assertRegex(str(ctx.exception), r"missing locator|missing source locator")

        hashed = MINI_YAML.replace(
            '      claim: "Eq. (1): identity statement"\n',
            '      locator: "arXiv:0000.00000v1 Eq. (1)"\n',
        )
        _write(self.paper / "formalization.yaml", hashed)
        with self.assertRaises(ad.AdapterError) as ctx:
            ad.convert_paper(self.paper)
        self.assertIn("missing locator/hash", str(ctx.exception))

        empty_hash = MINI_YAML.replace(
            '      status: "formalized"\n',
            '      status: "formalized"\n      sha256: ""\n',
        )
        _write(self.paper / "formalization.yaml", empty_hash)
        with self.assertRaises(ad.AdapterError) as ctx:
            ad.convert_paper(self.paper)
        self.assertIn("hash", str(ctx.exception))

    def test_malformed_divergence_metadata_fails(self) -> None:
        bad = MINI_YAML.replace(
            '  divergences: "See README.md, Formalization Notes"\n',
            "  divergences:\n    - note: broken\n",
        )
        _write(self.paper / "formalization.yaml", bad)
        with self.assertRaises(ad.AdapterError) as ctx:
            ad.convert_paper(self.paper)
        self.assertRegex(str(ctx.exception), r"divergence|locator")

    def test_oversized_raw_text_is_rejected(self) -> None:
        excerpt = "PAPERTEXT " * 80
        bad = MINI_YAML.replace(
            '      claim: "Eq. (1): identity statement"\n',
            f'      claim: "{excerpt}"\n',
        )
        _write(self.paper / "formalization.yaml", bad)
        with self.assertRaises(ad.AdapterError) as ctx:
            ad.convert_paper(self.paper)
        self.assertIn("oversized raw-text", str(ctx.exception))

    def test_mutated_frozen_statement_without_ruling_fails(self) -> None:
        manifest = ad.convert_paper(self.paper)
        lock = ad.emit_lock(self.paper, manifest)
        lock_path = self.paper / "antidrift" / "freeze.lock.json"
        rulings_path = self.paper / "antidrift" / "rulings.jsonl"
        _write(lock_path, json.dumps(lock, indent=2) + "\n")
        _write(rulings_path, "")
        ad.check_freeze_lock(lock_path, rulings_path, [self.paper])

        _write(self.paper / "lean" / "MiniPaper.lean", "theorem mini_id (n : Nat) : n = n + 0 := rfl\n")
        with self.assertRaises(ad.AdapterError) as ctx:
            ad.check_freeze_lock(lock_path, rulings_path, [self.paper])
        self.assertIn("without ruling", str(ctx.exception))

        current = ad.current_decl_hash([self.paper], "mini_id")
        self.assertIsNotNone(current)
        ruling = {
            "declaration": "mini_id",
            "old_hash": lock["declarations"][0]["decl_sha256"],
            "new_hash": current["decl_sha256"],
            "reason": "fixture restatement",
            "recommended_option": "update lock",
            "chosen_option": "update lock",
        }
        _write(rulings_path, json.dumps(ruling) + "\n")
        ad.check_freeze_lock(lock_path, rulings_path, [self.paper])

    def test_unlocked_repo_skips_freeze(self) -> None:
        manifests = ad.check_repo_adapter(self.tmp)
        self.assertEqual(len(manifests), 1)
        self.assertFalse((self.tmp / "antidrift" / "freeze.lock.json").exists())

    def test_generated_manifest_omits_claim_prose(self) -> None:
        manifest = ad.convert_paper(self.paper)
        blob = json.dumps(manifest)
        self.assertNotIn("identity statement", blob)
        self.assertIn("arXiv:0000.00000v1", manifest["source"]["locator"])
        self.assertTrue(ad.HASH_RE.fullmatch(manifest["claims"][0]["claim_sha256"]))


if __name__ == "__main__":
    unittest.main()
