# Modulation-free stabilized lasers

D. A. S. Heim et al., [Nature (2026)](https://doi.org/10.1038/s41586-026-11487-3).
The supplied PDF and text extractions in source/ are distributed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The metrics file
transcribes selected results. See [source mapping](ANCHORS.md) and [trust boundary](TCB.md).

Here “modulation-free” describes how the CL-MZI generates the locking
error signal. The SBS servo modulates pump power for fast actuation.
See [the source passages](ANCHORS.md#error-generation-and-feedback-actuation)
and the [separate film and waveguide dimensions](ANCHORS.md#film-deposition-and-waveguide-geometry).

## Audit evidence

The three files linked here are committed copies of the logs from
[CI run 51775759697](https://github.com/Englund-Garage/lean-physics-papers/actions/runs/51775759697).
CI writes fresh logs at the checkout root and uploads them in the
`axiom-audit-51775759697` artifact. The copies beside this README record
the [theorem axioms](theorem-axioms.log), [repository audit](axiom-audit.log)
and [kernel replay](replay.log) for the source commit in the
[indexing receipt](formalization_receipt.json). The repository audit covers
six paper libraries and two shared libraries. The repository checker compares
the receipt with the source hashes, theorem list, recorded axioms and kernel
replay. CI also compares fresh theorem output with the committed log.

## Reproduce locally

Run from the repository root with the pinned toolchain. These commands keep
the new logs in a temporary directory and leave the committed evidence intact.

```sh
set -e
paper=papers/nature/s41586-026-11487-3
out=$(mktemp -d)
echo "$out"
python3 tools/check_repo.py
lake build
lake env lean "$paper/PrintAxioms.lean" > "$out/theorem-axioms.log"
diff -u "$paper/theorem-axioms.log" "$out/theorem-axioms.log"
lean --version > "$out/replay.log"
lake env leanchecker -v NatureLasers >> "$out/replay.log" 2>&1
lake env lean tools/AxiomAudit.lean > "$out/axiom-audit.log"
python3 tools/check_repo.py --audit "$out/axiom-audit.log"
```

The proofs check mathematics and arithmetic on reported values. The paper's
measurements, approximations and physical interpretation require separate evidence.
