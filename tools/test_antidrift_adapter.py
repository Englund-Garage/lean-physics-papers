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
                if isinstance(text, str) and text.strip():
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
        self.assertRegex(str(ctx.exception), r"fidelity\.divergences|malformed divergence metadata")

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
            "schema_version": ad.RULING_SCHEMA,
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
        repo_lock = self.tmp / "antidrift" / "freeze.lock.json"
        paper_lock = self.paper / "antidrift" / "freeze.lock.json"
        self.assertEqual(repo_lock, self.tmp / "antidrift" / "freeze.lock.json")
        self.assertFalse(repo_lock.exists())
        self.assertFalse(paper_lock.exists())
        manifests = ad.check_repo_adapter(self.tmp)
        self.assertEqual(len(manifests), 1)
        self.assertFalse(repo_lock.exists())
        self.assertFalse(paper_lock.exists())
        # A lock at either path the checker actually reads must be enforced.
        _write(paper_lock, "{}\n")
        with self.assertRaises(ad.AdapterError):
            ad.check_repo_adapter(self.tmp)
        paper_lock.unlink()
        _write(repo_lock, "{}\n")
        with self.assertRaises(ad.AdapterError):
            ad.check_repo_adapter(self.tmp)
        repo_lock.unlink()

    def test_generated_manifest_omits_claim_prose(self) -> None:
        manifest = ad.convert_paper(self.paper)
        blob = json.dumps(manifest)
        self.assertNotIn("identity statement", blob)
        self.assertIn("arXiv:0000.00000v1", manifest["source"]["locator"])
        self.assertTrue(ad.HASH_RE.fullmatch(manifest["claims"][0]["claim_sha256"]))

    def test_hardened_negative_controls_and_scoping(self) -> None:
        # 1. Raw prose in fidelity.divergences string (even mentioning README.md) or missing README fails closed.
        raw_prose = MINI_YAML.replace(
            '  divergences: "See README.md, Formalization Notes"\n',
            '  divergences: "Model omits loss term in step 2"\n',
        )
        _write(self.paper / "formalization.yaml", raw_prose)
        with self.assertRaises(ad.AdapterError):
            ad.convert_paper(self.paper)
        prose_with_readme = MINI_YAML.replace(
            '  divergences: "See README.md, Formalization Notes"\n',
            '  divergences: "Model omits loss term; see README.md for details"\n',
        )
        _write(self.paper / "formalization.yaml", prose_with_readme)
        with self.assertRaises(ad.AdapterError):
            ad.convert_paper(self.paper)
        _write(self.paper / "formalization.yaml", MINI_YAML)
        (self.paper / "README.md").unlink()
        with self.assertRaises(ad.AdapterError):
            ad.convert_paper(self.paper)
        _write(self.paper / "README.md", "# Mini\n\n## Formalization Notes\n\n- fixture\n")

        # Structured divergence entries must carry an explicit sha256; do not hash the locator.
        missing_div_hash = MINI_YAML.replace(
            '  divergences: "See README.md, Formalization Notes"\n',
            '  divergences:\n    - locator: "arXiv:0000.00000v1 Eq. (1)"\n',
        )
        _write(self.paper / "formalization.yaml", missing_div_hash)
        with self.assertRaises(ad.AdapterError) as div_hash_ctx:
            ad.convert_paper(self.paper)
        self.assertIn("missing locator/hash", str(div_hash_ctx.exception))
        _write(self.paper / "formalization.yaml", MINI_YAML)

        # 2. Empty divergence list allowed when formalization has zero divergences.
        clean_div = MINI_YAML.replace(
            '  divergences: "See README.md, Formalization Notes"\n',
            "  divergences: []\n",
        )
        _write(self.paper / "formalization.yaml", clean_div)
        mf_empty = ad.convert_paper(self.paper)
        self.assertEqual(mf_empty["divergences"], [])

        # 3. Qualified name must not resolve to an unrelated namespace via short-name fallback.
        _write(
            self.paper / "lean" / "MiniPaper.lean",
            "namespace Other\ntheorem mini_id (n : Nat) : n = n := rfl\nend Other\n",
        )
        self.assertIsNone(ad.current_decl_hash([self.paper], "TargetNs.mini_id"))
        self.assertIsNotNone(ad.current_decl_hash([self.paper], "Other.mini_id"))

        # noncomputable section is a scope: a later bare end must not pop the namespace.
        _write(
            self.paper / "lean" / "MiniPaper.lean",
            "namespace P2009_13029.Ham\n"
            "noncomputable section\n"
            "theorem inside_ham (n : Nat) : n = n := rfl\n"
            "end\n"
            "theorem after_section (n : Nat) : n = n := rfl\n"
            "end P2009_13029.Ham\n",
        )
        self.assertIsNotNone(ad.current_decl_hash([self.paper], "P2009_13029.Ham.inside_ham"))
        self.assertIsNotNone(ad.current_decl_hash([self.paper], "P2009_13029.Ham.after_section"))

        # 4. Paper-scoped rulings prevent cross-paper unlocking.
        paper2 = self.tmp / "papers" / "arxiv" / "1111.11111"
        _write(paper2 / "formalization.yaml", MINI_YAML.replace("0000.00000", "1111.11111"))
        _write(paper2 / "README.md", "# Mini2\n\n## Formalization Notes\n\n- fixture 2\n")
        _write(paper2 / "lean" / "MiniPaper.lean", "theorem mini_id (n : Nat) : n = n := rfl\n")
        _write(self.paper / "lean" / "MiniPaper.lean", MINI_LEAN)
        _write(self.paper / "formalization.yaml", MINI_YAML)
        cur1 = ad.current_decl_hash([self.paper], "mini_id", paper_id="0000.00000")
        assert cur1 is not None
        repo_lock = self.tmp / "antidrift" / "freeze.lock.json"
        repo_rulings = self.tmp / "antidrift" / "rulings.jsonl"
        _write(
            repo_lock,
            json.dumps(
                {
                    "schema_version": ad.LOCK_SCHEMA,
                    "hash_algorithm": "sha256",
                    "declarations": [{**cur1, "paper_id": "1111.11111"}],
                }
            )
            + "\n",
        )
        _write(paper2 / "lean" / "MiniPaper.lean", "theorem mini_id (n : Nat) : n = n + 0 := rfl\n")
        new2 = ad.current_decl_hash([paper2], "mini_id", paper_id="1111.11111")
        assert new2 is not None
        _write(
            repo_rulings,
            json.dumps(
                {
                    "schema_version": ad.RULING_SCHEMA,
                    "paper_id": "0000.00000",
                    "declaration": "mini_id",
                    "old_hash": cur1["decl_sha256"],
                    "new_hash": new2["decl_sha256"],
                    "reason": "wrong paper",
                    "recommended_option": "keep frozen",
                    "chosen_option": "keep frozen",
                }
            )
            + "\n",
        )
        with self.assertRaises(ad.AdapterError):
            ad.check_freeze_lock(repo_lock, repo_rulings, [self.paper, paper2])

        # 5. Numeric arxiv_version normalized, duplicate claim_id & claim_number=0 handled, invalid UTF-8 fail-closed, --paper traversal rejected.
        _write(self.paper / "lean" / "MiniPaper.lean", MINI_LEAN)
        num_ver = MINI_YAML.replace('    arxiv_version: "v1"', '    arxiv_version: "2"')
        _write(self.paper / "formalization.yaml", num_ver)
        self.assertIn("arXiv:0000.00000v2", ad.convert_paper(self.paper)["source"]["locator"])

        yaml_zero = MINI_YAML.replace(
            '    - decl_or_module: "mini_id"\n      claim: "Eq. (1): identity statement"',
            '    - claim_number: 0\n      claim: "Identity"',
        )
        _write(self.paper / "formalization.yaml", yaml_zero)
        mf0 = ad.convert_paper(self.paper)
        self.assertEqual(mf0["claims"][0]["id"], "claim-0")
        self.assertIn("Claim 0", mf0["claims"][0]["source"]["locator"])

        dup_yaml = MINI_YAML.replace(
            "fidelity:\n",
            '    - decl_or_module: "mini_id"\n      claim: "Eq. (1): identity statement"\n      status: "formalized"\nfidelity:\n',
        )
        _write(self.paper / "formalization.yaml", dup_yaml)
        with self.assertRaises(ad.AdapterError) as dup_ctx:
            ad.convert_paper(self.paper)
        self.assertRegex(str(dup_ctx.exception), r"duplicate claim id")

        # Explicit claim hash mismatch fails closed.
        bad_hash_yaml = MINI_YAML.replace(
            '      status: "formalized"\n',
            f'      status: "formalized"\n      sha256: "{"0" * 64}"\n',
        )
        _write(self.paper / "formalization.yaml", bad_hash_yaml)
        with self.assertRaises(ad.AdapterError) as hash_ctx:
            ad.convert_paper(self.paper)
        self.assertIn("explicit hash does not match", str(hash_ctx.exception))

        # Missing Formalization Notes section in README fails closed.
        _write(self.paper / "formalization.yaml", MINI_YAML)
        _write(self.paper / "README.md", "# Mini\n\n## Other Section\n")
        with self.assertRaises(ad.AdapterError) as readme_ctx:
            ad.convert_paper(self.paper)
        self.assertIn("Formalization Notes", str(readme_ctx.exception))
        _write(self.paper / "README.md", "# Mini\n\n## Formalization Notes\n\n- fixture\n")

        # String literal containing declaration/namespace syntax must not pollute Lean index.
        _write(
            self.paper / "lean" / "MiniPaper.lean",
            'def banner : String := "\nnamespace Phantom\ntheorem fake_decl : True := trivial\n"\n'
            "namespace RealNs\ntheorem mini_id (n : Nat) : n = n := rfl\nend RealNs\n",
        )
        idx = ad.index_lean(self.paper)
        self.assertNotIn("Phantom.fake_decl", idx)
        self.assertNotIn("fake_decl", idx)
        self.assertIn("RealNs.mini_id", idx)
        _write(self.paper / "lean" / "MiniPaper.lean", MINI_LEAN)

        # Unknown paper_id in freeze lock is reported as missing paper directory, not removed decl.
        missing_lock = self.tmp / "antidrift" / "missing-paper.lock.json"
        missing_rulings = self.tmp / "antidrift" / "missing-paper.jsonl"
        _write(
            missing_lock,
            json.dumps(
                {
                    "schema_version": ad.LOCK_SCHEMA,
                    "hash_algorithm": "sha256",
                    "declarations": [{**cur1, "paper_id": "9999.99999"}],
                }
            )
            + "\n",
        )
        _write(missing_rulings, "")
        with self.assertRaises(ad.AdapterError) as miss_ctx:
            ad.check_freeze_lock(missing_lock, missing_rulings, [self.paper])
        self.assertIn("missing paper directory", str(miss_ctx.exception))

        # Lock entries must include the required value_sha256 key, even when the value is null.
        lock_missing_value = dict(cur1)
        lock_missing_value.pop("value_sha256", None)
        missing_value_lock = self.tmp / "antidrift" / "missing-value.lock.json"
        _write(
            missing_value_lock,
            json.dumps(
                {
                    "schema_version": ad.LOCK_SCHEMA,
                    "hash_algorithm": "sha256",
                    "declarations": [lock_missing_value],
                }
            )
            + "\n",
        )
        with self.assertRaises(ad.AdapterError) as value_ctx:
            ad.validate_lock(json.loads(missing_value_lock.read_text()), missing_value_lock)
        self.assertIn("value_sha256", str(value_ctx.exception))

        # Ruling missing schema_version fails load_rulings, and rulings schema requires schema_version.
        ruling_no_ver = self.tmp / "antidrift" / "no-ver.jsonl"
        _write(
            ruling_no_ver,
            json.dumps(
                {
                    "declaration": "mini_id",
                    "old_hash": cur1["decl_sha256"],
                    "new_hash": ad.REMOVED,
                    "reason": "test",
                    "recommended_option": "keep frozen",
                    "chosen_option": "keep frozen",
                }
            )
            + "\n",
        )
        with self.assertRaises(ad.AdapterError) as ver_ctx:
            ad.load_rulings(ruling_no_ver)
        self.assertIn("schema_version", str(ver_ctx.exception))
        ruling_schema = json.loads((ROOT / "antidrift" / "schema" / "rulings.schema.json").read_text())
        self.assertIn("schema_version", ruling_schema["required"])

        _write(self.paper / "formalization.yaml", MINI_YAML)
        (self.paper / "lean" / "BadUtf8.lean").write_bytes(b"\xff\xfe")
        with self.assertRaises(ad.AdapterError):
            ad.index_lean(self.paper)
        (self.paper / "lean" / "BadUtf8.lean").unlink()

        # --emit-lock --paper succeeds even when an unrelated paper is malformed.
        broken = self.tmp / "papers" / "arxiv" / "9999.88888"
        _write(broken / "formalization.yaml", "version: v0.4\n")
        _write(broken / "README.md", "# Broken\n")
        emit_out = self.tmp / "single.lock.json"
        self.assertEqual(
            ad.main(["--root", str(self.tmp), "--emit-lock", str(emit_out), "--paper", "0000.00000"]),
            0,
        )
        self.assertTrue(emit_out.exists())
        shutil.rmtree(broken, ignore_errors=True)

        # Same-indent YAML sequences under mapping keys parse cleanly.
        same_indent_yaml = MINI_YAML.replace("  - title:", "- title:").replace("    arxiv:", "  arxiv:").replace("    arxiv_version:", "  arxiv_version:").replace("    doi:", "  doi:")
        same_indent_yaml = same_indent_yaml.replace("    - \"propext\"", "  - \"propext\"").replace("    - \"Classical.choice\"", "  - \"Classical.choice\"").replace("    - \"Quot.sound\"", "  - \"Quot.sound\"")
        _write(self.paper / "formalization.yaml", same_indent_yaml)
        self.assertEqual(ad.convert_paper(self.paper)["paper_id"], "0000.00000")
        _write(self.paper / "formalization.yaml", MINI_YAML)

        # Unmatched `end` does not wipe enclosing namespaces.
        _write(
            self.paper / "lean" / "MiniPaper.lean",
            "namespace OuterNs\nend NonExistent\ntheorem kept_ns (n : Nat) : n = n := rfl\nend OuterNs\n",
        )
        self.assertIsNotNone(ad.current_decl_hash([self.paper], "OuterNs.kept_ns"))
        _write(self.paper / "lean" / "MiniPaper.lean", MINI_LEAN)

        # emit_lock fails closed if any non-parenthetical Lean name does not resolve.
        bad_decl_yaml = MINI_YAML.replace('decl_or_module: "mini_id"', 'decl_or_module: "missing_decl"')
        _write(self.paper / "formalization.yaml", bad_decl_yaml)
        bad_mf = ad.convert_paper(self.paper)
        with self.assertRaises(ad.AdapterError) as emit_ctx:
            ad.emit_lock(self.paper, bad_mf)
        self.assertIn("unresolvable Lean name", str(emit_ctx.exception))
        _write(self.paper / "formalization.yaml", MINI_YAML)

        # Explicit locator without a structural citation/equation/section reference fails closed.
        bad_loc_yaml = MINI_YAML.replace(
            '      claim: "Eq. (1): identity statement"\n',
            '      locator: "arbitrary prose with no citation reference"\n      sha256: "' + ("a" * 64) + '"\n',
        )
        _write(self.paper / "formalization.yaml", bad_loc_yaml)
        with self.assertRaises(ad.AdapterError) as loc_ctx:
            ad.convert_paper(self.paper)
        self.assertIn("explicit locator", str(loc_ctx.exception))
        _write(self.paper / "formalization.yaml", MINI_YAML)

        # Repo-level freeze lock consults per-paper rulings.jsonl when repo rulings.jsonl is empty.
        _write(self.paper / "lean" / "MiniPaper.lean", "theorem mini_id (n : Nat) : n = n + 0 := rfl\n")
        mutated_cur = ad.current_decl_hash([self.paper], "mini_id", paper_id="0000.00000")
        assert mutated_cur is not None
        _write(
            repo_lock,
            json.dumps(
                {
                    "schema_version": ad.LOCK_SCHEMA,
                    "hash_algorithm": "sha256",
                    "declarations": [{**cur1, "paper_id": "0000.00000"}],
                }
            )
            + "\n",
        )
        _write(repo_rulings, "")
        _write(
            self.paper / "antidrift" / "rulings.jsonl",
            json.dumps(
                {
                    "schema_version": ad.RULING_SCHEMA,
                    "declaration": "mini_id",
                    "old_hash": cur1["decl_sha256"],
                    "new_hash": mutated_cur["decl_sha256"],
                    "reason": "paper-local authorized change",
                    "recommended_option": "update lock",
                    "chosen_option": "update lock",
                }
            )
            + "\n",
        )
        ad.check_repo_adapter(self.tmp)
        repo_lock.unlink()
        repo_rulings.unlink()
        (self.paper / "antidrift" / "rulings.jsonl").unlink()
        _write(self.paper / "lean" / "MiniPaper.lean", MINI_LEAN)

        self.assertEqual(ad.main(["--root", str(self.tmp), "--emit-lock", str(self.tmp / "out.json"), "--paper", "../../etc"]), 1)

        # 6. Comment stripping preserves apostrophes and escaped quotes, and nested comment stripping handles strings.
        self.assertEqual(ad._strip_comment("reason: Shannon's note # real comment"), "reason: Shannon's note")
        self.assertEqual(ad._strip_comment('doi: "10.1234/a\\"b # inside" # outer'), 'doi: "10.1234/a\\"b # inside"')
        # Verify repo rulings.jsonl (0-byte empty file) loads cleanly.
        self.assertEqual(ad.load_rulings(ROOT / "antidrift" / "rulings.jsonl"), [])


if __name__ == "__main__":
    unittest.main()
