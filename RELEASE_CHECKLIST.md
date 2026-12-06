# Release checklist

- [ ] CI green on `main` (hygiene, build, axiom audit, audit-vs-yaml).
- [ ] Only arXiv-posted papers in `papers/arxiv/`; nothing unpublished in the tree or history.
- [ ] `lake-manifest.json` lists only public packages: Mathlib and its dependencies, foundation-ax, AxQMLib.
- [ ] Secret scan of tree and full history clean (tokens, keys, internal hostnames, local paths).
- [ ] Each `formalization.yaml` axiom list equals the audit output; partial and not-formalizable
      claims are listed, not hidden.
- [ ] `LICENSE` (Apache-2.0) present; source-paper licenses listed per paper.
- [ ] Owner approval for public visibility.
- [ ] Release tag `vX.Y.Z` on the green commit; GitHub release notes list the papers and axiom audit.

## Adding a paper
1. `papers/arxiv/<id>/lean/Arxiv<id with _>.lean` + submodules; register a `[[lean_lib]]` in `lakefile.toml`
   and import it in `tools/AxiomAudit.lean`.
2. `formalization.yaml` and `README.md` (claim table, formalization notes, attribution).
3. CI must be green before merge.
