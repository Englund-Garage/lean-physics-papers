# Anchor map: arXiv:2606.29687v1 → Lean

| Paper anchor (v1 PDF) | Lean declaration | File | Relation |
|---|---|---|---|
| p. 1 abstract; p. 2 Eq. (1); p. 3 Conjecture 1 | `P2606_29687.fgg_conjecture` | P2606_29687/Bridge.lean | FORMALIZES |
| p. 2 Eq. (2) QAOA state (Postulate-2 circuit) | `P2606_29687.qaoaState`, `qaoaEvolve`, `toEvo`, `toPureN_mul`, `toPureN_qaoaStateAux`, `toEvo_cost_op`, `toEvo_mixer_op`, `qaoaState_eq_toPure`, `toPure`, `norm_toLp_eq_one` | P2606_29687/Bridge.lean | FORMALIZES |
| p. 2 Eq. (3) r_p = 1 − ε_res | `P2606_29687.approxRatio`, `P2606_29687.approxRatio_eq_one_sub_residualEnergy` | P2606_29687/Bridge.lean | FORMALIZES |
| p. 2 Eq. (3) ⟨H_C⟩ as Born expectation | `P2606_29687.residualEnergy_eq_postulate`, `P2606_29687.expectation_toPure_toObs` | P2606_29687/Bridge.lean | SUPPORTS (postulate bridge) |
| p. 2 Eq. (4) r*_p = max r_p | `P2606_29687.fgg_conjecture` (`IsGreatest`) | P2606_29687/Bridge.lean | FORMALIZES |
| p. 2 Eq. (5) H_C, observable | `P2606_29687.costHamiltonian_isHermitian`, `P2606_29687.costObs`, `QAOA.IsingChain.ringOfDisagreesCouplings` | Bridge.lean; upstream | FORMALIZES |
| p. 2 Eq. (5) text, spectrum [−n, n] | `P2606_29687.approxRatio` (normalization only) | P2606_29687/Bridge.lean | CONDITIONAL (not proved) |
| p. 2 Eq. (6) modes k_ℓ = ℓπ/(p+1) | `QAOA.IsingChain.JordanWigner.waveVectorABC`, `K_ABC_card` | upstream MomentumModes/Basic.lean | FORMALIZES |
| p. 2 Eq. (8) mode decomposition | `QAOA.IsingChain.residualEnergy_eq_one_div_two_P_plus_two_add_modes_sum`, `QAOA.IsingChain.epsilonMode_nonneg` | upstream JordanWigner/Decomposition.lean | FORMALIZES |
| p. 3 Eq. (11) simultaneous steering | `QAOA.IsingChain.Achievability.exists_angles_epsilonMode_eq_zero` | upstream Achievability/Angles.lean | FORMALIZES |
| p. 3 "encoded by residualEnergy_isLeast [19]" | `QAOA.IsingChain.Achievability.residualEnergy_isLeast` | upstream Achievability/Tightness.lean | FORMALIZES |
| p. 3 lower bound | `QAOA.IsingChain.residualEnergy_lower_bound` | upstream UpperBound/ResidualEnergyBound.lean | FORMALIZES |
| p. 3 attainment | `QAOA.IsingChain.Achievability.residualEnergy_attained` | upstream Achievability/Tightness.lean | FORMALIZES |
