# Anti-drift adapter

This directory holds the public-safe anti-drift schemas for `lean-physics-papers`.
The adapter in `tools/antidrift_adapter.py` maps each paper's `formalization.yaml`
into a locator-and-hash manifest. Generated records carry source locators
(DOI, arXiv, equation, section, appendix) and SHA-256 digests. They do not carry
paper prose or full-text excerpts.

The freeze-lock and rulings formats match
`axiomatic-world-model/antidrift/` (`antidrift-freeze-lock-v1`, rulings.jsonl).
Existing papers that have not frozen declarations yet are left unlocked.
When a repo-level or per-paper `freeze.lock.json` is present, a mutated frozen
statement fails unless `rulings.jsonl` records a matching unfreeze ruling.

## Local run

```bash
python3 tools/antidrift_adapter.py --check
python3 tools/test_antidrift_adapter.py
python3 tools/check_repo.py
```
