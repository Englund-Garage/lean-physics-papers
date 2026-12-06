# A Machine-Verified Proof of a Quantum-Optimization Conjecture (`arxiv-2606.29687`)

Lean 4 formalization of the main result of:

> Uri Kol, Maor Ben-Shahar, Kfir Sulimany, Dirk Englund, *A Machine-Verified Proof of a Quantum-Optimization Conjecture*, [arXiv:2606.29687v1](https://arxiv.org/abs/2606.29687v1) (2026).

Lean library: `Arxiv2606_29687` (sources in `lean/`, module root `P2606_29687`). The full claim-by-claim table is in [`LEDGER.md`](LEDGER.md).

## Main result

`P2606_29687.fgg_conjecture`: for `n` even and `2p + 2 ≤ n`, the best QAOA approximation ratio on the ring of disagrees is exactly `(2p+1)/(2p+2)`, stated as `IsGreatest` (the maximum is attained).

The expectation value `⟨H_C⟩` is supplied by the Born-rule postulate of [`foundation-ax`](https://github.com/Englund-Garage/foundation-ax) (`QITFoundation`, on top of AxQMLib), and the QAOA layers are the Postulate-2 evolutions `exp(−iγH_C)`, `exp(−iβB)`. The combinatorial and spectral core (Jordan–Wigner modes, pseudospin dynamics, QSP achievability) lives in the shared library `QuantumOptimization`.

## Claims

| Lean declaration / module | Claim | Status |
|---|---|---|
| `fgg_conjecture` | Conjecture 1 / Eqs. (1), (4) | formalized |
| `approxRatio_eq_one_sub_residualEnergy` | Eq. (3) | formalized |
| `qaoaState_eq_toPure` | Eq. (2), circuit of unitary layers | formalized |
| `costHamiltonian_isHermitian` | Eq. (5), `H_C` is an observable | formalized |
| `approxRatio` | spectrum of `H_C` is `[−n, n]` | partial: used as normalization, not derived |
| (none) | DLA dimension `O(p)`, `so(2n)` closure | not formalized |

## Axioms

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (checked in CI by `tools/AxiomAudit.lean`). No `sorry`, no `native_decide`, no project-local axioms. The postulates of quantum mechanics are structures of AxQMLib (`AxQM.QSystem`, `AxQM.Evolution`, ...), not Lean axioms.

## Formalization Notes

- The paper's `E_min = −n`, `E_max = n` normalization is used, not derived (row 5 of the ledger).
- The per-mode Bloch vector is evaluated at `(γ, −β)`, a mixer-sign reparametrization that does not change the optimum.
- Paper errors found: none in the mathematical statements checked.

## Source & Attribution

- Source paper license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/). The paper text is not redistributed here; Lean comments quote short excerpts for traceability.
- The Lean code is an independent formal restatement; statements may specialize or simplify the informal results. Check definitions before relying on them.
