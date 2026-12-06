/-
arXiv:2606.29687 (Kol, Ben-Shahar, Sulimany, Englund), "A Machine-Verified Proof of a
Quantum-Optimization Conjecture".

Rebase of the upstream proof (urikol/QuantumOptimization@2f92a179, vendored and ported to the
Lean v4.36.0 / Mathlib 8b36beaa pin under `QuantumOptimization/`) onto the foundation-ax
quantum postulates (`AxQM.QSystem`, `PureState`, `Observable`,
`PureState.expectation`). The chain is explicit:

  paper Conjecture 1 (`fgg_conjecture`)
    ← `approxRatio_eq_one_sub_residualEnergy`  (paper Eq. (3): r_p = 1 − ε_res)
    ← `residualEnergy_eq_postulate`            (upstream ⟨ψ|H_C|ψ⟩ = postulate expectation)
    ← `qaoaState_eq_toPure`                    (Postulate-2 circuit = upstream QAOA ket)
    ← `toPureN_qaoaStateAux`, `toPureN_mul`     (each layer U_B(β_ℓ)U_C(γ_ℓ) is `Evolution.evolvePure`)
    ← `toEvo`                                   (upstream unitaries as foundation-ax `Evolution`s)
    ← `expectation_toPure_toObs`               (Born-rule expectation on ℂ^(2^N))
    ← AxQM.PureState.expectation_eq_re_inner (foundation-ax) + Mathlib
    ← upstream `residualEnergy_isLeast` (lower bound + attainability; Mathlib only)
-/
import QuantumOptimization.QAOA.IsingChain.Achievability.Tightness
import QITFoundation.Postulates.Observable
import AxQM.Postulates.Evolution
import QITFoundation.Postulates.Dynamics

namespace P2606_29687

open AxQM Quantum.Operators

noncomputable section

/-! ## Postulate 1: the N-qubit system and its pure states -/

/-- The `N`-qubit system as an foundation-ax `QSystem`: `ℂ^(2^N)` with the Euclidean inner
product (`2^N = Qubits.NQubitDim N`, the upstream dimension). -/
abbrev qubitSystem (N : ℕ) : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin (2 ^ N)))

/-- Upstream normalization `⟨ψ|ψ⟩ = 1` is the Euclidean norm condition. -/
lemma norm_toLp_eq_one {n : ℕ} (ψ : NormKet n) : ‖(WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ (Fin n))‖ = 1 := by
  have h := ψ.normalized
  unfold Ket.IsNormalized at h
  rw [bra_mul_ket_eq] at h
  have h2 : ‖(WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : (∑ i, ((‖ψ.vec i‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Ket.dag]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast this
  have h0 : 0 ≤ ‖(WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ (Fin n))‖ := norm_nonneg _
  nlinarith [h2, h0]

/-- An upstream normalized `N`-qubit ket as an foundation-ax pure state. -/
def toPure {N : ℕ} (ψ : Qubits.NQubitNormKet N) : PureState (qubitSystem N) where
  vec := WithLp.toLp 2 ψ.vec
  normalized := norm_toLp_eq_one ψ

/-! ## Observables: Hermitian matrices on ℂ^(2^N) -/

/-- A Hermitian upstream operator as an foundation-ax observable. -/
def toObs {N : ℕ} (H : Qubits.NQubitOp N) (hH : H.IsHermitian) : Observable (qubitSystem N) where
  op := Matrix.toEuclideanCLM (𝕜 := ℂ) H
  selfAdjoint := (Matrix.isHermitian_iff_isSelfAdjoint.mp hH).map Matrix.toEuclideanCLM

/-- Born-rule expectation: the foundation-ax `PureState.expectation` of `toObs H` in `toPure ψ`
is the real part of the upstream bra-op-ket `⟨ψ|H|ψ⟩`. -/
theorem expectation_toPure_toObs {N : ℕ} (ψ : Qubits.NQubitNormKet N) (H : Qubits.NQubitOp N)
    (hH : H.IsHermitian) :
    (toPure ψ).expectation (toObs H hH) = (ψ.toKet.dag * (H * ψ.toKet)).re := by
  rw [PureState.expectation_eq_re_inner]
  change (inner ℂ (WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ (Fin (2 ^ N)))
    (Matrix.toEuclideanCLM (𝕜 := ℂ) H (WithLp.toLp 2 ψ.vec))).re = _
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  simp only [bra_mul_ket_eq, op_mul_ket_vec, Ket.dag]
  simp [dotProduct, mul_comm]

/-! ## The ring-of-disagrees cost observable -/

/-- Each bond `Z_k Z_{k+1}` is Hermitian (upstream lemma, made public in the port). -/
theorem costHamiltonian_isHermitian (N : ℕ) :
    (IsingModel.isingChainHamiltonianOp (QAOA.IsingChain.ringOfDisagreesCouplings N)).IsHermitian := by
  unfold IsingModel.isingChainHamiltonianOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_smul, (QAOA.IsingChain.UpperBound.chainPairInteraction_isHermitian k).eq]
  simp

/-- `H_C = Σ_j σ^z_j σ^z_{j+1}` (paper Eq. (5), periodic) as an foundation-ax observable. -/
def costObs (N : ℕ) : Observable (qubitSystem N) :=
  toObs _ (costHamiltonian_isHermitian N)

/-! ## Postulate 2: QAOA layers as foundation-ax evolutions -/

/-- The `n`-level system `ℂⁿ` (Postulate 1); `qubitSystem N = modelSystem (2 ^ N)`. -/
abbrev modelSystem (n : ℕ) : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin n))

/-- An upstream normalized ket on `ℂⁿ` as an foundation-ax pure state. -/
def toPureN {n : ℕ} (ψ : NormKet n) : PureState (modelSystem n) where
  vec := WithLp.toLp 2 ψ.vec
  normalized := norm_toLp_eq_one ψ

/-- An upstream unitary (`U†U = UU† = 1`) as an foundation-ax `Evolution` (Postulate 2). -/
def toEvo {n : ℕ} (U : UnitaryOp n) : Evolution (modelSystem n) where
  op := Matrix.toEuclideanCLM (𝕜 := ℂ) U.toOp
  unitary := by
    have h1 : star U.toOp * U.toOp = 1 := by rw [Matrix.star_eq_conjTranspose]; exact U.unitary_left
    have h2 : U.toOp * star U.toOp = 1 := by rw [Matrix.star_eq_conjTranspose]; exact U.unitary_right
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · change star (Matrix.toEuclideanCLM (𝕜 := ℂ) U.toOp) * Matrix.toEuclideanCLM (𝕜 := ℂ) U.toOp = 1
      rw [← map_star, ← map_mul, h1, map_one]
    · change Matrix.toEuclideanCLM (𝕜 := ℂ) U.toOp * star (Matrix.toEuclideanCLM (𝕜 := ℂ) U.toOp) = 1
      rw [← map_star, ← map_mul, h2, map_one]

/-- Applying an upstream unitary to a ket is the Postulate-2 evolution of the pure state. -/
theorem toPureN_mul {n : ℕ} (U : UnitaryOp n) (ψ : NormKet n) :
    toPureN (U * ψ) = (toEvo U).evolvePure (toPureN ψ) := by
  ext1
  show WithLp.toLp 2 (Matrix.mulVec U.toOp ψ.vec) = Matrix.toEuclideanCLM (𝕜 := ℂ) U.toOp (WithLp.toLp 2 ψ.vec)
  rw [Matrix.toEuclideanCLM_toLp]

/-- Depth-`d` QAOA circuit by Postulate 2: layer `ℓ` evolves by `U_C^ℓ` then `U_B^ℓ`
(`Evolution.evolvePure`), in the upstream layer order. -/
def qaoaEvolve {n : ℕ} (d : ℕ) : (Fin d → UnitaryOp n) → (Fin d → UnitaryOp n) →
    PureState (modelSystem n) → PureState (modelSystem n) :=
  Nat.rec (motive := fun d => (Fin d → UnitaryOp n) → (Fin d → UnitaryOp n) →
      PureState (modelSystem n) → PureState (modelSystem n))
    (fun _ _ φ => φ)
    (fun _ ih C M φ => ih (QAOA.tailFamily C) (QAOA.tailFamily M)
      ((toEvo (M 0)).evolvePure ((toEvo (C 0)).evolvePure φ)))
    d

/-- The upstream recursive QAOA ket is the Postulate-2 circuit applied to the initial pure state. -/
theorem toPureN_qaoaStateAux {n : ℕ} (d : ℕ) : ∀ (C M : Fin d → UnitaryOp n) (ψ0 : NormKet n),
    toPureN (QAOA.qaoaStateAux d C M ψ0) = qaoaEvolve d C M (toPureN ψ0) := by
  induction d
  · intro C M ψ0
    rfl
  · rename_i d ih
    intro C M ψ0
    show toPureN (QAOA.qaoaStateAux d (QAOA.tailFamily C) (QAOA.tailFamily M)
      (QAOA.applyLayer (C 0) (M 0) ψ0)) = qaoaEvolve d (QAOA.tailFamily C) (QAOA.tailFamily M)
        ((toEvo (M 0)).evolvePure ((toEvo (C 0)).evolvePure (toPureN ψ0)))
    rw [ih, QAOA.applyLayer, toPureN_mul, toPureN_mul]

/-- Cost layer of the ring circuit: `U_C(γ) = exp(−iγ H_C)` as an evolution (upstream spec). -/
theorem toEvo_cost_op (N : ℕ) (γ : ℝ) :
    (toEvo ((QAOA.IsingChain.ringQAOA N).costUnitary γ)).op =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (QAOA.costExponential (QAOA.isingChainCostHamiltonian
          (QAOA.IsingChain.ringOfDisagreesCouplings N)) γ) := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) ((QAOA.IsingChain.ringQAOA N).costUnitary γ).toOp = _
  rw [(QAOA.IsingChain.ringQAOA N).costUnitary_spec γ]

/-- Mixer layer of the ring circuit: `U_B(β) = exp(−iβ B)` as an evolution (upstream spec). -/
theorem toEvo_mixer_op (N : ℕ) (β : ℝ) :
    (toEvo ((QAOA.IsingChain.ringQAOA N).mixerUnitary β)).op =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (QAOA.mixerExponential (QAOA.isingChainMixerHamiltonian N) β) := by
  show Matrix.toEuclideanCLM (𝕜 := ℂ) ((QAOA.IsingChain.ringQAOA N).mixerUnitary β).toOp = _
  rw [(QAOA.IsingChain.ringQAOA N).mixerUnitary_spec β]

/-! ## Layers as Hamiltonian propagators (foundation-ax `Observable.propagator`) -/

/-- A Hermitian upstream operator as an foundation-ax observable (Hamiltonian). -/
def hamObs {N : ℕ} (C : Qubits.NQubitHermitianOp N) : Observable (qubitSystem N) :=
  toObs C.toOp C.isHermitian

/-- The measured cost observable is the cost Hamiltonian that generates the cost layers. -/
theorem costObs_eq_hamObs (N : ℕ) :
    costObs N = hamObs (QAOA.isingChainCostHamiltonian (QAOA.IsingChain.ringOfDisagreesCouplings N)) :=
  rfl

open scoped Matrix.Norms.L2Operator in
/-- `exp(−iγC)` on matrices is the foundation-ax propagator `U(0 → γ)` of `C` (ℏ = 1), transported
by `toEuclideanCLM` (a continuous `⋆`-algebra isomorphism, so it commutes with `exp`). -/
theorem exp_eq_propagator_op {N : ℕ} (C : Qubits.NQubitHermitianOp N) (γ : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-γ * Complex.I) • (C : Op (2 ^ N)))) =
      ((hamObs C).propagator 1 0 γ).op := by
  rw [Observable.propagator_op]
  let _ : NormedAlgebra ℚ (Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (qubitSystem N →L[ℂ] qubitSystem N) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Continuous (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (2 ^ N))) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (2 ^ N))
         map_add' := map_add _
         map_smul' := map_smul _ } :
        Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ →ₗ[ℂ] (qubitSystem N →L[ℂ] qubitSystem N))
  have h := NormedSpace.map_exp (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (2 ^ N))) hc
    ((-γ * Complex.I) • (C : Op (2 ^ N)))
  have hs : Matrix.toEuclideanCLM (𝕜 := ℂ) ((-γ * Complex.I) • (C : Op (2 ^ N))) =
      (-Complex.I * ((γ - 0 : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) • (hamObs C).op := by
    rw [map_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    push_cast
    ring
  rw [← hs]
  first
    | exact h
    | (convert h using 2 <;> first | rfl | exact Subsingleton.elim (α := NormedAlgebra ℚ _) _ _)

/-- Cost layer = propagator of the cost Hamiltonian for time `γ`. -/
theorem toEvo_cost_eq_propagator (N : ℕ) (γ : ℝ) :
    toEvo ((QAOA.IsingChain.ringQAOA N).costUnitary γ) = (costObs N).propagator 1 0 γ := by
  ext1
  rw [toEvo_cost_op, costObs_eq_hamObs, ← exp_eq_propagator_op]
  rfl

/-- Mixer layer = propagator of the mixer Hamiltonian `B = Σ σˣ` for time `β`. -/
theorem toEvo_mixer_eq_propagator (N : ℕ) (β : ℝ) :
    toEvo ((QAOA.IsingChain.ringQAOA N).mixerUnitary β) =
      (hamObs (QAOA.isingChainMixerHamiltonian N)).propagator 1 0 β := by
  ext1
  rw [toEvo_mixer_op, ← exp_eq_propagator_op]
  rfl

/-- A depth-`d` circuit of Postulate-2 evolutions: layer `ℓ` applies `C ℓ` then `M ℓ`. -/
def circuit {S : QSystem} (d : ℕ) : (Fin d → Evolution S) → (Fin d → Evolution S) →
    PureState S → PureState S :=
  Nat.rec (motive := fun d => (Fin d → Evolution S) → (Fin d → Evolution S) →
      PureState S → PureState S)
    (fun _ _ φ => φ)
    (fun _ ih C M φ => ih (QAOA.tailFamily C) (QAOA.tailFamily M) ((M 0).evolvePure ((C 0).evolvePure φ)))
    d

theorem qaoaEvolve_eq_circuit {n : ℕ} (d : ℕ) : ∀ (C M : Fin d → UnitaryOp n) (φ : PureState (modelSystem n)),
    qaoaEvolve d C M φ = circuit d (fun i => toEvo (C i)) (fun i => toEvo (M i)) φ := by
  induction d
  · intro C M φ
    rfl
  · rename_i d ih
    intro C M φ
    exact ih (QAOA.tailFamily C) (QAOA.tailFamily M) _

/-- The depth-`P` QAOA state `|γ, β⟩ = e^{−iβ_P B} e^{−iγ_P H_C} ⋯ e^{−iβ_1 B} e^{−iγ_1 H_C} |+⟩^{⊗N}`
(paper Eq. (2)), built from foundation-ax Hamiltonian propagators (`Observable.propagator`, ℏ = 1)
acting by `Evolution.evolvePure` on the uniform superposition. -/
def qaoaState (N P : ℕ) (γ β : Fin P → ℝ) : PureState (qubitSystem N) :=
  circuit P (fun i => (costObs N).propagator 1 0 (γ i))
    (fun i => (hamObs (QAOA.isingChainMixerHamiltonian N)).propagator 1 0 (β i))
    (toPureN (QAOA.uniformState (2 ^ N)))

/-- The propagator circuit is the upstream unitary circuit (`qaoaEvolve` of the layer unitaries). -/
theorem qaoaState_eq_qaoaEvolve (N P : ℕ) (γ β : Fin P → ℝ) :
    qaoaState N P γ β =
      qaoaEvolve P (fun i => (QAOA.IsingChain.ringQAOA N).costUnitary (γ i))
        (fun i => (QAOA.IsingChain.ringQAOA N).mixerUnitary (β i))
        (toPureN (QAOA.uniformState (2 ^ N))) := by
  rw [qaoaEvolve_eq_circuit, qaoaState]
  simp only [toEvo_cost_eq_propagator, toEvo_mixer_eq_propagator]

/-- The Postulate-2 propagator circuit equals the upstream QAOA ket (wrapped as a pure state). -/
theorem qaoaState_eq_toPure (N P : ℕ) (γ β : Fin P → ℝ) :
    qaoaState N P γ β =
      toPure (QAOA.standardIsingChainExponentialQAOAState (QAOA.IsingChain.ringQAOA N) γ β) := by
  rw [qaoaState_eq_qaoaEvolve, ← toPureN_qaoaStateAux]
  rfl

/-- Upstream residual energy, rewritten through the foundation-ax expectation postulate:
`ε_res = (⟨H_C⟩ − E_min)/(E_max − E_min)` with `E_min = −N`, `E_max = N`. -/
theorem residualEnergy_eq_postulate (N P : ℕ) (γ β : Fin P → ℝ) :
    QAOA.IsingChain.residualEnergy (QAOA.IsingChain.ringQAOA N) γ β =
      (qaoaState N P γ β).expectation (costObs N) / (2 * N) + 1 / 2 := by
  rw [qaoaState_eq_toPure]
  unfold QAOA.IsingChain.residualEnergy costObs
  rw [expectation_toPure_toObs]
  rfl

/-! ## Paper Eq. (3) and Conjecture 1 -/

/-- Approximation ratio (paper Eq. (3)): `r_p = (E_max − ⟨H_C⟩)/(E_max − E_min)` with
`E_max = N`, `E_min = −N`, the expectation taken by the foundation-ax postulate. -/
def approxRatio (N P : ℕ) (γ β : Fin P → ℝ) : ℝ :=
  ((N : ℝ) - (qaoaState N P γ β).expectation (costObs N)) / ((N : ℝ) - (-(N : ℝ)))

/-- Paper Eq. (3): `r_p = 1 − ε_res` (needs `N ≠ 0`). -/
theorem approxRatio_eq_one_sub_residualEnergy {N P : ℕ} (hN : N ≠ 0) (γ β : Fin P → ℝ) :
    approxRatio N P γ β = 1 - QAOA.IsingChain.residualEnergy (QAOA.IsingChain.ringQAOA N) γ β := by
  rw [residualEnergy_eq_postulate, approxRatio]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp
  ring

/-- **Conjecture 1 (FGG), as stated in the paper.** For the ring of disagrees with `N` even and
`2P + 2 ≤ N`, the optimal depth-`P` QAOA approximation ratio, with `⟨H_C⟩` given by the
foundation-ax expectation postulate, is exactly `(2P+1)/(2P+2)`. -/
theorem fgg_conjecture {N P : ℕ} (hN_even : 2 ∣ N) (hP : 2 * P + 2 ≤ N) :
    IsGreatest {r | ∃ γ β : Fin P → ℝ, approxRatio N P γ β = r}
      ((2 * P + 1 : ℝ) / (2 * P + 2)) := by
  have hN : N ≠ 0 := by omega
  have hL := QAOA.IsingChain.Achievability.residualEnergy_isLeast hN_even hP
  have e : (2 * P + 1 : ℝ) / (2 * P + 2) = 1 - 1 / (2 * P + 2) := by
    field_simp; ring
  rw [e]
  constructor
  · obtain ⟨γ, β, h⟩ := hL.1
    exact ⟨γ, β, by rw [approxRatio_eq_one_sub_residualEnergy hN, h]⟩
  · rintro r ⟨γ, β, rfl⟩
    rw [approxRatio_eq_one_sub_residualEnergy hN]
    have := hL.2 ⟨γ, β, rfl⟩
    linarith

end

end P2606_29687
