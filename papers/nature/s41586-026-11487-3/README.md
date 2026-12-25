# Modulation-free stabilized lasers

D. A. S. Heim et al., [Nature (2026)](https://doi.org/10.1038/s41586-026-11487-3).
The supplied PDF and text extractions in source/ are distributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The metrics file
transcribes selected results. See [source mapping](ANCHORS.md) and [trust boundary](TCB.md).

Here “modulation-free” describes how the CL-MZI generates the locking
error signal. The SBS servo modulates pump power for fast actuation.
See [the source passages](ANCHORS.md#error-generation-and-feedback-actuation)
and the [separate film and waveguide dimensions](ANCHORS.md#film-deposition-and-waveguide-geometry).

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

[CI run 51659233141](https://github.com/Englund-Garage/lean-physics-papers/actions/runs/51659233141)
produced [theorem axioms](theorem-axioms.log), [repository audit](axiom-audit.log)
and [replay output](replay.log). The [indexing receipt](formalization_receipt.json)
identifies the tested source commit before the evidence was added. The audit
counts six paper libraries and two shared libraries.
