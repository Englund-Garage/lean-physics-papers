# Anchor map: arXiv:2009.13029 → Lean

Suppl. = Supplemental Information (PDF pp. 8–17), equations printed there as (1)–(10), (5a)–(5d);
written (S…) in Lean docstrings.

| Paper anchor | Lean declaration | Relation |
|---|---|---|
| Suppl. p. 9 Eq. (5a) | `P2009_13029.rhsA`, `P2009_13029.rhsA0` (non-depleted) | FORMALIZES (definition) |
| Suppl. p. 9 Eq. (5b) | `P2009_13029.rhsB` | FORMALIZES (definition) |
| Suppl. p. 9 Eq. (5c) | `P2009_13029.εOutPrinted` (as printed), `P2009_13029.εOut` (corrected) | FORMALIZES |
| Suppl. p. 9 Eq. (5c) inconsistency | `P2009_13029.printedS5c_reflects_more` | REFUTES-AS-PRINTED |
| Suppl. p. 9 Eq. (5d) | `P2009_13029.εSHG` | FORMALIZES (definition) |
| Suppl. p. 9 Eq. (6), α_a | `P2009_13029.steadyA_iff`, `P2009_13029.printedS6_not_steady` | REFUTES-AS-PRINTED (sign) |
| Suppl. p. 9 Eq. (6), α_b | `P2009_13029.steadyB_iff` | FORMALIZES |
| Suppl. p. 9 Eq. (7) | `P2009_13029.normSq_αa`, `P2009_13029.PSHG_eq_alpha`, `P2009_13029.PSHG_eq_Pp`, `P2009_13029.PSHG` | FORMALIZES |
| Suppl. p. 9 "maximized when δ_a = δ_b = 0" | `P2009_13029.PSHG_le_resonant` | FORMALIZES |
| Suppl. p. 9 Eq. (8) | `P2009_13029.PSHG_resonant_Q` | FORMALIZES (Q ↔ κ convention named) |
| Suppl. p. 9 Eqs. (9),(10); main p. 2 Eq. (1) | `P2009_13029.ηSHG`, `P2009_13029.ηSHG_eq` | FORMALIZES |
| Suppl. p. 9 critical coupling κ^c = κ^m + κ^r | `P2009_13029.crit_a`, `P2009_13029.crit_b` | FORMALIZES |
| Main p. 2 Eq. (2) / Suppl. Eq. (2), g | `P2009_13029.gCoupling` | FORMALIZES (definition) |
| Main p. 2 "g ∝ ω_a³, η_SHG ∝ ω_a²" | `P2009_13029.gCoupling_scale`, `P2009_13029.gCoupling_scale_freq`, `P2009_13029.ηSHG_scale` | FORMALIZES (fixed-material assumptions named) |
| Suppl. Eq. (5a,b) lossless limit | `P2009_13029.manleyRowe` | SUPPORTS |
| Suppl. Eq. (5) steady-state energy balance | `P2009_13029.photon_balance` | SUPPORTS (with corrected (5c)) |
| Suppl. p. 8 Eq. (4) / p. 9 Eq. (5) input–output (quantum layer) | `P2009_13029.cavityEvolution`, `QPPhotonics.Cavity.S`, `QPPhotonics.Cavity.S_unitary` | FORMALIZES (postulate model) |
| Suppl. p. 9 Eq. (5c) corrected, from postulates | `P2009_13029.εOut_eq_S`, `P2009_13029.power_balance_from_postulates`, `P2009_13029.reflected_power_eq_born` | FORMALIZES |
| Suppl. p. 9 Eq. (5c) as printed vs Postulate 2 | `P2009_13029.printedS5c_not_evolution` | REFUTES-AS-PRINTED |
| Suppl. p. 9 Eq. (7) on the postulate trace | `P2009_13029.lossAmp_eq_S`, `P2009_13029.loss_power_eq_born`, `P2009_13029.normSq_αa_traced`, `P2009_13029.PSHG_traced` | FORMALIZES |

## SI Eq. (1) Hamiltonian chain (added 2026-11-30)
| Paper anchor | Lean |
|---|---|
| SI Eq. (1), H/ħ (Suppl. p. 8) | `P2009_13029.Ham.Hm`, `Hm_eq_modes`, `Hm_isHermitian`, `Hobs` |
| Bosonic modes a, b and CCR (implicit in Eq. (1)) | `QPPhotonics.Fock.ccr_trunc`, `Ham.ccr_a`, `Ham.ccr_b`, `Ham.comm_a_b`, `Ham.comm_a_bdag` |
| (S4) Heisenberg(-Langevin) equations | `QPPhotonics.heisenberg_mean`, `Ham.comm_a_H`, `Ham.comm_b_H`, `Ham.heisenberg_a`, `Ham.heisenberg_b` |
| c-number replacement → (S5a,b) | `Ham.heisenberg_{a,b}_meanField`, `Ham.langevinA_eq_rhsA`, `Ham.langevinB_eq_rhsB`, `Ham.stationary_S5` |
| (S5c) input–output, Eq. (1) phase | `Ham.εOutH`, `Ham.εOutH_eq`, `Ham.power_balance_hamiltonian` |
| (S6) α_a vs Eq. (1) | `Ham.printedS6_is_eq1_steady`, `Ham.drive_phase_eq1_vs_S5a` |
| (S7) from a Postulate-2 state | `Ham.PSHG_from_state` |
| Manley–Rowe (quantum) | `Ham.comm_NMR_H`, `Ham.manleyRowe_quantum` |
