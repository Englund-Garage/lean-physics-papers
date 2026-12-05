# A Quantum Router Architecture for High-Fidelity Entanglement Flows in Quantum Networks (`arxiv-2005.01852`)

Lean 4 formalization (standard Lean axioms only) of selected results from:

> Yuan Lee, Eric Bersin, Axel Dahlberg, Stephanie Wehner, Dirk Englund, *A Quantum Router Architecture for High-Fidelity Entanglement Flows in Quantum Networks*, [arXiv:2005.01852v3](https://arxiv.org/abs/2005.01852v3); npj Quantum Information 8, 75 (2022), doi:[10.1038/s41534-022-00582-8](https://doi.org/10.1038/s41534-022-00582-8).

Lean library: `Arxiv2005_01852` (sources in `lean/`). Imported from `Englund-Garage/cqn-repeater-lean` @ `1e455340`.

## Claims

| Lean declaration / module | Claim | Status |
|---|---|---|
| `lee_router_kernel_drift` | Suppl. Note 2, Eq. (1): one-step backlog drift E[Δ_{t+1}|Δ_t=d] = d(1−p) | formalized |
| `lee_router_stationary_second_moment` | Suppl. Note 2, Eq. (2): exact stationary identity (2−p)E[Δ²] = (1−p)(m−E|Δ|); the printed chain is an upper bound | formalized (exact identity; see notes) |
| `lee_router_rate_bounds` | Suppl. Note 2: router rate bounds | formalized |

## Axioms

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (checked in CI by `tools/AxiomAudit.lean`). No `sorry`, no `native_decide`, no project-local axioms.

## Formalization Notes

- Suppl. Note 2, Eq. (2) as printed is an upper bound; the exact stationary identity is what is formalized.
- Classical/probabilistic model only (router Markov chain). No quantum-state statements.

## Source & Attribution

- Source paper license: arXiv non-exclusive distribution license 1.0 (https://arxiv.org/licenses/nonexclusive-distrib/1.0/). The paper text is not redistributed here; Lean comments quote short excerpts for traceability.
- The Lean code is an independent formal restatement; statements may specialize or simplify the informal results. Check definitions before relying on them.
