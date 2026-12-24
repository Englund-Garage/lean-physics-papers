# Modulation-free stabilized lasers

D. A. S. Heim et al., [Nature (2026)](https://doi.org/10.1038/s41586-026-11487-3).
The supplied PDF and text extractions in source/ are distributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The metrics file
transcribes selected results. See [source mapping](ANCHORS.md) and [trust boundary](TCB.md).

Run from the repository root with the pinned toolchain.

```sh
python3 tools/check_repo.py
lake build NatureLasers
lake env lean papers/nature/s41586-026-11487-3/PrintAxioms.lean
lake env leanchecker -v NatureLasers
lake build
lake env lean tools/AxiomAudit.lean > axiom-audit.log
python3 tools/check_repo.py --audit axiom-audit.log
```

The proofs check mathematics and arithmetic on reported values. The paper's
measurements, approximations and physical interpretation require separate evidence.
