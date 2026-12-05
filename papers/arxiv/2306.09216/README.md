# Scalable Quantum Networks: Congestion-Free Hierarchical Entanglement Routing with Error Correction (`arxiv-2306.09216`)

Lean 4 formalization (standard Lean axioms only) of selected results from:

> Hyeongrak Choi, Marc G. Davis, Álvaro G. Iñesta, Dirk R. Englund, *Scalable Quantum Networks: Congestion-Free Hierarchical Entanglement Routing with Error Correction*, [arXiv:2306.09216v2](https://arxiv.org/abs/2306.09216v2).

Lean library: `Arxiv2306_09216` (sources in `lean/`). Imported from `Englund-Garage/qtn-2306-09216-lean` @ `bf7cd2bf`.

## Claims

| Lean declaration / module | Claim | Status |
|---|---|---|
| `Swaps` | Claims 1–4: swap counts, Eqs. 1–4 | formalized |
| `Scaling` | Claims 5–9: asymptotics, sublinear overhead iff a_k < k, App. C bound | formalized |
| `Appendix` | Claims 10–13: App. D Eq. 8, App. E sum bound, App. B probabilities (printed branch formula inexact) | formalized |
| `Overhead` | Claim 14: O(N^{log_k a} log_k N) overhead with matching lower bound | formalized |
| `Constants` | Claims 15–16: dense overhead and Eq. 7 constants (paper's ≲19t taken as model input) | formalized (in the stated model) |
| `Nested, CoverOpt` | Claim 19: App. D Eqs. 9–14 (Eq. 14 exponent finding) | formalized |
| `Lerch, LerchCont` | Claim 20: App. E Lerch closed form incl. analytic continuation | formalized |
| `Congestion` | Claim 17: App. A congestion (0.115 N_e², 1.832 N_e) | **PARTIAL**: Proved: expected count C(N_e,2)·p, quadratic scaling, fit consistency |25/216−0.115|<0.001. Missing: derivation of p = 25/108 (quoted from the literature) and the Monte-Carlo per-node fits. |
| `Covering` | Claim 18: App. C disk-covering a_k values | **PARTIAL**: Proved: 4 unit disks cover the radius-√2 disk, tightness of that configuration, square-lattice a₄ = 2. Missing: optimality of √2 over all 4-disk configurations and the other a_k literature values. |
| — | Claim 21: Sec. V simulations / figures | **NOT FORMALIZABLE**: Monte-Carlo / numerical simulation outputs; empirical data, not theorems. |

## Axioms

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (checked in CI by `tools/AxiomAudit.lean`). No `sorry`, no `native_decide`, no project-local axioms.

## Formalization Notes

- Ported from Lean/Mathlib v4.34.1 to v4.35.0 with module rename QTN → Arxiv2306_09216; no proof changes were needed.
- Claims 17 and 18 are PARTIAL and claim 21 is NOT FORMALIZABLE; see status.claims.

## Source & Attribution

- Source paper license: arXiv non-exclusive distribution license 1.0 (https://arxiv.org/licenses/nonexclusive-distrib/1.0/). The paper text is not redistributed here; Lean comments quote short excerpts for traceability.
- The Lean code is an independent formal restatement; statements may specialize or simplify the informal results. Check definitions before relying on them.
