# Zero-Added-Loss Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks (`arxiv-2206.03670`)

Lean 4 formalization (standard Lean axioms only) of selected results from:

> Kevin C. Chen, Prajit Dhara, Mikkel Heuck, Yuan Lee, Wenhan Dai, Saikat Guha, Dirk Englund, *Zero-Added-Loss Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks*, [arXiv:2206.03670v3](https://arxiv.org/abs/2206.03670v3); Phys. Rev. Applied 19, 054029 (2023), doi:[10.1103/PhysRevApplied.19.054029](https://doi.org/10.1103/PhysRevApplied.19.054029).

Lean library: `Arxiv2206_03670` (sources in `lean/`). Imported from `Englund-Garage/cqn-repeater-lean` @ `1e455340`.

## Claims

| Lean declaration / module | Claim | Status |
|---|---|---|
| `zalm_multiplexed_success` | Sec. III.B: multiplexed success probability | formalized |
| `zalm_switch_tree_efficiency` | Sec. III.A: switch-tree efficiency | formalized |
| `zalm_detector_multiphoton_bound` | Sec. III.C: detector multiphoton bound | formalized |
| `zalm_memory_limited_sqrt_eta` | Eq. (16), App. F.1: memory-limited p_success → √η/(2−√η) ≈ √η/2 | formalized (exact version of the approximation) |
| `zalm_rate_large_k_limit` | Sec. VI, Eqs. (16)–(18): large-k rate limit | formalized |

## Axioms

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (checked in CI by `tools/AxiomAudit.lean`). No `sorry`, no `native_decide`, no project-local axioms.

## Formalization Notes

- The memory-limited ≈ √η/2 statement is formalized exactly as a limit plus two-sided bounds.
- Classical/probabilistic rate model only. No quantum-state statements.

## Source & Attribution

- Source paper license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/). The paper text is not redistributed here; Lean comments quote short excerpts for traceability.
- The Lean code is an independent formal restatement; statements may specialize or simplify the informal results. Check definitions before relying on them.
