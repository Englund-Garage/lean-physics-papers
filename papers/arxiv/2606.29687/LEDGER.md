# Claim ledger: arXiv:2606.29687v1, "A Machine-Verified Proof of a Quantum-Optimization Conjecture"

Kol, Ben-Shahar, Sulimany, Englund (dated June 30, 2026). Source: original arXiv PDF (v1); no alphaXiv text used for any statement.

Toolchain: Lean v4.36.0 and Mathlib `8b36beaa` (AxQMLib's pin). foundation-ax
(`QITFoundation`) v0.2.0 supplies the quantum postulates (namespace `AxQM`).
Modules: `P2606_29687/Bridge.lean` (paper layer), `QuantumOptimization/**` (vendored upstream proof,
urikol/QuantumOptimization@2f92a179, Apache-2.0, ported v4.28 → v4.35 → v4.36; see `PORT_NOTES.md`).
Axiom audit: `tools/AxiomAudit.lean` (run in CI).
Totals (paper layer, after the 2026-11-30 Postulate-2 re-point): **11 theorems/lemmas + 10 defs, 0 sorry/admit/axiom/native_decide/opaque/implemented_by**.
Every audited closure (gate: 18 = 12 paper-layer incl. the Evolution layer + 6 upstream headline theorems) is exactly
`[propext, Classical.choice, Quot.sound]`; the build fails if any other axiom appears (axiom gate in `tools/AxiomAudit.lean`).
Clean build of all 78 project modules: 0 `declaration uses 'sorry'` warnings.

Status key:
- **PROVED**: holds exactly as stated.
- **CONDITIONAL**: proved under a hypothesis the paper leaves unstated, with the hypothesis named.
- **FALSE-AS-PRINTED**: the literal statement is wrong (Lean counterexample or Lean fact).
- **UNDER-SPEC**: the paper does not define enough to state the claim.
- **EMPIRICAL**: not formalizable.

Postulate trace (named intermediate lemmas, no shortcuts):

```
fgg_conjecture                                  (Conjecture 1 / Eq. (1),(4))
  ← approxRatio_eq_one_sub_residualEnergy       (Eq. (3): r_p = 1 − ε_res)
     ← residualEnergy_eq_postulate               (upstream ⟨ψ|H_C|ψ⟩ ≡ postulate expectation)
        ← qaoaState_eq_toPure                    (Eq. (2) state built by Postulate 2 = upstream ket)
           ← qaoaState := circuit of Observable.propagator (costObs) 1 0 γ_ℓ, propagator (B) 1 0 β_ℓ
             [QITFoundation.Postulates.Dynamics, foundation-ax]
           ← qaoaState_eq_qaoaEvolve, qaoaEvolve_eq_circuit
           ← toEvo_cost_eq_propagator, toEvo_mixer_eq_propagator, exp_eq_propagator_op
             (toEuclideanCLM(exp(−iγC)) = propagator op; Mathlib NormedSpace.map_exp)
           ← qaoaEvolve                          (|+⟩^⊗N evolved layer by layer: Evolution.evolvePure)
           ← toPureN_qaoaStateAux, toPureN_mul   (U·ψ on kets ≡ evolvePure on PureStates)
           ← toEvo                               (proved-unitary U ↦ AxQM.Evolution, Postulate 2)
           ← toEvo_cost_op, toEvo_mixer_op       (layers are exp(−iγH_C), exp(−iβB); upstream spec)
           ← AxQM.Evolution, Evolution.evolvePure [QITFoundation.Postulates.Evolution]
        ← expectation_toPure_toObs               (Born-rule expectation on ℂ^(2^N))
           ← AxQM.PureState.expectation, AxQM.Observable, AxQM.PureState,
             AxQM.QSystem.ofModel        (foundation-ax postulates 1–2)
           ← Mathlib: Matrix.toEuclideanCLM, ContinuousLinearMap.reApplyInnerSelf, Matrix.IsHermitian
  ← QAOA.IsingChain.Achievability.residualEnergy_isLeast  (upstream, Mathlib-only)
     ← residualEnergy_lower_bound, residualEnergy_attained
        ← residualEnergy_eq_one_div_two_P_plus_two_add_modes_sum (Eq. (8)), epsilonMode_nonneg,
          exists_angles_epsilonMode_eq_zero (Eq. (11))
```


| # | Paper claim (anchor) | Status | Lean |
|---|---|---|---|
| 1 | Conjecture 1 / Eq. (1),(4): for n even and 2p+2 ≤ n, r*_p = max_{γ,β} r_p(γ,β) = (2p+1)/(2p+2) exactly (p. 1 abstract, p. 2 Eq. (1), p. 3 Conj. 1) | **PROVED**, with ⟨H_C⟩ supplied by the foundation-ax expectation postulate; stated as `IsGreatest` (the max is attained) | `P2606_29687.fgg_conjecture`  |
| 2 | Lean encoding: `residualEnergy_isLeast` says 1/(2p+2) is the least attainable residual energy (p. 3, ref. [19]) | **PROVED** (upstream, re-checked on the v4.36 pin) | `QAOA.IsingChain.Achievability.residualEnergy_isLeast` |
| 3 | Eq. (3): r_p = ⟨C⟩/C_max = (E_max − ⟨H_C⟩)/(E_max − E_min) =: 1 − ε_res (p. 2) | **PROVED** (needs n ≠ 0, implied by 2p+2 ≤ n) | `approxRatio`, `approxRatio_eq_one_sub_residualEnergy`, `residualEnergy_eq_postulate` |
| 4 | Eq. (5): H_C = Σ σ^z_j σ^z_{j+1} on the ring, mixer B = Σ σ^x_j; H_C is an observable (p. 2) | **PROVED** (Hermiticity → `AxQM.Observable`) | `costHamiltonian_isHermitian`, `costObs`, upstream `ringOfDisagreesCouplings` |
| 5 | Eq. (5) text: "Its spectrum is [−n, n]", so E_min = −n, E_max = n, C_max = n for n even (p. 2) | **CONDITIONAL**: E_min = −n and E_max = n enter as the normalization in `approxRatio` (as in upstream `residualEnergy`). The spectral statement itself is not yet proved in Lean (true and elementary: H_C is diagonal in the computational basis with entries n − 2·#disagreements). Open follow-up item | `approxRatio` (definition) |
| 6 | Eq. (2): depth-p QAOA state |γ,β⟩ = Π e^{−iβ_ℓ B} e^{−iγ_ℓ H_C} |+⟩^{⊗n}, normalized (p. 2) | **PROVED** through Postulate 2 (with foundation-ax, `qaoaState` is defined as the circuit of foundation-ax Hamiltonian propagators `Observable.propagator H 1 0 t`, proved equal to the unitary circuit): `qaoaState` is the uniform superposition evolved by the 2p layer `AxQM.Evolution`s (`Evolution.evolvePure`). Each layer is a proved-unitary `exp(−iγ_ℓH_C)` / `exp(−iβ_ℓB)`, and the circuit equals the upstream ket (`qaoaState_eq_toPure`). Normalization comes from unitarity, not from wrapping | `qaoaState`, `qaoaEvolve`, `toEvo`, `toPureN_mul`, `toPureN_qaoaStateAux`, `toEvo_cost_op`, `toEvo_mixer_op`, `qaoaState_eq_toPure`, `toPure`, `norm_toLp_eq_one`; upstream `standardIsingChainExponentialQAOAState` |
| 7 | Eq. (6): p decoupled momentum modes k_ℓ = ℓπ/(p+1), ℓ = 1..p (p. 2) | **PROVED** (upstream: `waveVectorABC P n = 2(n+1)π/(2P+2)`, `K_ABC_card : card = P`) | `QAOA.IsingChain.JordanWigner.waveVectorABC`, `K_ABC_card` |
| 8 | Eq. (8): ε_res = 1/(2p+2) + (1/(2p+2)) Σ_k ε_k, ε_k ≥ 0 (p. 2, after Mbeng–Fazio–Santoro) | **PROVED** (upstream; modes evaluated at (γ, −β), a mixer-sign reparametrization) | `residualEnergy_eq_one_div_two_P_plus_two_add_modes_sum`, `epsilonMode_nonneg` |
| 9 | Eq. (11): ∃ γ, β with ε_k(γ,β) = 0 for all k (the open gap; p. 3) | **PROVED** (upstream, via QSP realizability) | `QAOA.IsingChain.Achievability.exists_angles_epsilonMode_eq_zero` |
| 10 | Lower bound r_p ≤ (2p+1)/(2p+2) for all angles (p. 3, "the bound is saturated exactly when…") | **PROVED** | `residualEnergy_lower_bound`; upper half of `fgg_conjecture` |
| 11 | Eqs. (7),(9),(10): Anderson pseudospin Zeeman fields, per-mode SO(3) rotations, SU(2) lift (pp. 2–4) | **PROVED** as upstream intermediate lemmas (JordanWigner/PseudospinDynamics/Achievability.BlochBridge); not re-stated in the paper layer | upstream `QuantumOptimization/QAOA/IsingChain/**` |
| 12 | "Human verification is required only for the structural scaffolding" (abstract) | **EMPIRICAL** (methodological claim). The scaffolding here is checked by the frozen statement + this ledger | — |
| 13 | Found with an LLM ("Claude Fable 5"), feedback loop with Lean (abstract, Fig. 1) | **EMPIRICAL** | — |
| 14 | DLA has dimension O(p) rather than O(4^n); Jordan–Wigner bilinears close into so(2n) (p. 4) | **UNDER-SPEC** for this formalization: not needed by the proof and not formalized | — |

Paper errors found: **none** in the mathematical statements checked (Eqs. (1)–(8), (11), Conj. 1).
Remarks: (i) the paper's E_min/E_max normalization (row 5) is used, not derived; (ii) upstream evaluates the per-mode
Bloch vector at (γ, −β) (mixer-convention adjustment, documented in upstream `ResidualEnergyBound.lean`
and `Geometry.lean`); this is a reparametrization of the angles and does not affect the optimum.
