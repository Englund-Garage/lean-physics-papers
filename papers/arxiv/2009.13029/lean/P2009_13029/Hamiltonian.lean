/-
arXiv:2009.13029, Supplemental Information Eq. (1): the operator Hamiltonian of the doubly resonant
SHG cavity coupled to its waveguide modes,

  H/ħ = δa a†a + δb b†b + [g a†² b + g* a² b†] + √(2κa^c)(εp* a + εp a†) + √(2κb^c)(εs* b + εs b†),

and the chain from the foundation-ax postulates to the coupled-mode equations (S5):

  (1) two truncated bosonic modes `a = ann Na ⊗ 1`, `b = 1 ⊗ ann Nb` with `[a,b] = [a,b†] = 0` and the
      truncated CCR `[a,a†] = 1 − (Na+1) Pa`, `[b,b†] = 1 − (Nb+1) Pb` (`Pa`, `Pb` top-level projectors);
  (2) `H` Hermitian, hence an foundation-ax `Observable`;
  (3) Heisenberg equations `d⟨a⟩/dt = −i⟨[a,H]⟩`, `d⟨b⟩/dt = −i⟨[b,H]⟩` from `U(t) = exp(−itH)`
      (`QPPhotonics.heisenberg_mean`), with `[a,H]`, `[b,H]` computed exactly (truncation defects kept);
  (4) input–output in the Hamiltonian's phase convention, `ε_out = ε_p − i√(2κa^c) α_a`, and power balance;
  (5) mean-field (coherent-state) closure + Langevin damping ⇒ (S5a,b) exactly (with the input phase
      `ε_p ↦ −ε_p`), linking to the conversion-efficiency theorems (`PSHG_eq_Pp`).

Hypotheses that are NOT derived (CONDITIONAL, stated as explicit hypotheses): the Markov/Langevin
damping `−κ⟨a⟩` (system–bath input–output), the coherent-state factorization `⟨a†b⟩ = ⟨a⟩*⟨b⟩`,
`⟨a²⟩ = ⟨a⟩²`, vanishing truncation-defect means, and (for S7) the paper's undepleted-pump step.
-/
import P2009_13029.Quantum
import QPPhotonics.Fock
import QPPhotonics.Heisenberg

namespace P2009_13029.Ham

open Matrix Complex AxQM QPPhotonics QPPhotonics.Fock

open scoped Kronecker

noncomputable section

variable (Na Nb : ℕ)

/-- Two-mode Fock index `(n_a, n_b)`, truncated at `Na`, `Nb` photons. -/
abbrev Idx := Fin (Na + 1) × Fin (Nb + 1)

/-- Two-mode operators (matrix tier). -/
abbrev Mat := Matrix (Idx Na Nb) (Idx Na Nb) ℂ

/-- The two-mode cavity as an foundation-ax system. -/
abbrev cavSys := QSystem.ofModel (EuclideanSpace ℂ (Idx Na Nb))

/-- Commutator. -/
def ad {ι : Type*} [Fintype ι] [DecidableEq ι] (X M : Matrix ι ι ℂ) : Matrix ι ι ℂ := X * M - M * X

section adLemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma ad_add (X M M' : Matrix ι ι ℂ) : ad X (M + M') = ad X M + ad X M' := by
  simp only [ad]; noncomm_ring
lemma ad_smul (X M : Matrix ι ι ℂ) (c : ℂ) : ad X (c • M) = c • ad X M := by
  simp only [ad, mul_smul_comm, smul_mul_assoc, smul_sub]
lemma ad_one (X : Matrix ι ι ℂ) : ad X 1 = 0 := by simp [ad]
lemma ad_self (X : Matrix ι ι ℂ) : ad X X = 0 := by simp [ad]
end adLemmas

lemma sub_kron {m n : Type*} (A B : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (A - B) ⊗ₖ Y = A ⊗ₖ Y - B ⊗ₖ Y := by
  ext i j; simp [sub_mul]

lemma kron_sub {m n : Type*} (Y : Matrix m m ℂ) (A B : Matrix n n ℂ) :
    Y ⊗ₖ (A - B) = Y ⊗ₖ A - Y ⊗ₖ B := by
  ext i j; simp [mul_sub]

/-- `[X ⊗ 1, A ⊗ B] = [X, A] ⊗ B`. -/
lemma ad_kron_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ad (X ⊗ₖ (1 : Matrix n n ℂ)) (A ⊗ₖ B) = ad X A ⊗ₖ B := by
  simp only [ad, ← mul_kronecker_mul, one_mul, mul_one, sub_kron]

/-- `[1 ⊗ Y, A ⊗ B] = A ⊗ [Y, B]`. -/
lemma ad_kron_right {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Y : Matrix n n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ad ((1 : Matrix m m ℂ) ⊗ₖ Y) (A ⊗ₖ B) = A ⊗ₖ ad Y B := by
  simp only [ad, ← mul_kronecker_mul, one_mul, mul_one, kron_sub]

/-! ### (1) Two bosonic modes -/

/-- Pump-mode annihilation `a = ann ⊗ 1`. -/
def aM : Mat Na Nb := ann Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) (Fin (Nb + 1)) ℂ)
/-- SH-mode annihilation `b = 1 ⊗ ann`. -/
def bM : Mat Na Nb := (1 : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ) ⊗ₖ ann Nb
/-- Top-level projector of mode `a`. -/
def Pa : Mat Na Nb := topProj Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) (Fin (Nb + 1)) ℂ)
/-- Top-level projector of mode `b`. -/
def Pb : Mat Na Nb := (1 : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ) ⊗ₖ topProj Nb

lemma aM_conj : (aM Na Nb)ᴴ = cre Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) (Fin (Nb + 1)) ℂ) := by
  simp [aM, conjTranspose_kronecker]
lemma bM_conj : (bM Na Nb)ᴴ = (1 : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ) ⊗ₖ cre Nb := by
  simp [bM, conjTranspose_kronecker]

/-- **CCR (truncated), mode a**: `[a, a†] = 1 − (Na+1)·Pa`. -/
theorem ccr_a : ad (aM Na Nb) (aM Na Nb)ᴴ = 1 - ((Na : ℂ) + 1) • Pa Na Nb := by
  rw [aM_conj, aM, ad_kron_left, ad, ccr_trunc, sub_kron, smul_kronecker, one_kronecker_one, Pa]

/-- **CCR (truncated), mode b**: `[b, b†] = 1 − (Nb+1)·Pb`. -/
theorem ccr_b : ad (bM Na Nb) (bM Na Nb)ᴴ = 1 - ((Nb : ℂ) + 1) • Pb Na Nb := by
  rw [bM_conj, bM, ad_kron_right, ad, ccr_trunc, kron_sub, kronecker_smul, one_kronecker_one, Pb]

/-- Independent modes: `[a, b] = 0`. -/
theorem comm_a_b : ad (aM Na Nb) (bM Na Nb) = 0 := by
  rw [aM, bM, ad_kron_left, ad]; simp

/-- Independent modes: `[a, b†] = 0`. -/
theorem comm_a_bdag : ad (aM Na Nb) (bM Na Nb)ᴴ = 0 := by
  rw [bM_conj, aM, ad_kron_left, ad]; simp

/-! ### (2) The SI Eq. (1) Hamiltonian -/

variable (δa δb κca κcb : ℝ) (g εp εs : ℂ)

/-- SI Eq. (1), `H/ħ`, in tensor form. -/
def Hm : Mat Na Nb :=
  (δa : ℂ) • (num Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) (Fin (Nb + 1)) ℂ)) +
  (δb : ℂ) • ((1 : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ) ⊗ₖ num Nb) +
  g • ((cre Na * cre Na) ⊗ₖ ann Nb) + (starRingEnd ℂ g) • ((ann Na * ann Na) ⊗ₖ cre Nb) +
  ((Real.sqrt (2 * κca) : ℝ) : ℂ) •
    ((starRingEnd ℂ εp) • (ann Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) (Fin (Nb + 1)) ℂ)) +
      εp • (cre Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) (Fin (Nb + 1)) ℂ))) +
  ((Real.sqrt (2 * κcb) : ℝ) : ℂ) •
    ((starRingEnd ℂ εs) • ((1 : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ) ⊗ₖ ann Nb) +
      εs • ((1 : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ) ⊗ₖ cre Nb))

/-- The tensor form is literally SI Eq. (1) written in the mode operators `a`, `b`. -/
theorem Hm_eq_modes : Hm Na Nb δa δb κca κcb g εp εs =
    (δa : ℂ) • ((aM Na Nb)ᴴ * aM Na Nb) + (δb : ℂ) • ((bM Na Nb)ᴴ * bM Na Nb) +
    g • ((aM Na Nb)ᴴ * (aM Na Nb)ᴴ * bM Na Nb) +
    (starRingEnd ℂ g) • (aM Na Nb * aM Na Nb * (bM Na Nb)ᴴ) +
    ((Real.sqrt (2 * κca) : ℝ) : ℂ) • ((starRingEnd ℂ εp) • aM Na Nb + εp • (aM Na Nb)ᴴ) +
    ((Real.sqrt (2 * κcb) : ℝ) : ℂ) • ((starRingEnd ℂ εs) • bM Na Nb + εs • (bM Na Nb)ᴴ) := by
  rw [aM_conj, bM_conj]
  simp only [Hm, aM, bM, ← mul_kronecker_mul, one_mul, mul_one, num]

/-- **H is Hermitian.** -/
theorem Hm_isHermitian : (Hm Na Nb δa δb κca κcb g εp εs).IsHermitian := by
  have hn : ∀ N, (num N)ᴴ = num N := fun N => by simp [num, conjTranspose_mul]
  unfold Matrix.IsHermitian Hm
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one,
    hn, conjTranspose_mul, conjTranspose_conjTranspose, star_def, conj_ofReal, conj_conj, cre, num]
  module

/-- SI Eq. (1) as an foundation-ax observable (self-adjoint operator on the two-mode space). -/
def Hobs : Observable (cavSys Na Nb) where
  op := Matrix.toEuclideanCLM (𝕜 := ℂ) (Hm Na Nb δa δb κca κcb g εp εs)
  selfAdjoint := by
    have h : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) (Hm Na Nb δa δb κca κcb g εp εs)) :=
      (Matrix.isHermitian_iff_isSelfAdjoint.mp
        (Hm_isHermitian Na Nb δa δb κca κcb g εp εs)).map Matrix.toEuclideanCLM
    exact h

/-! ### (3) Commutators `[a, H]`, `[b, H]` (exact, truncation defects kept) -/

/-- Truncation defect in `[a, H]`. -/
def defA : Mat Na Nb :=
  ((Na : ℂ) + 1) • (g • ((topProj Na * cre Na) ⊗ₖ ann Nb) +
    (((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp) • (topProj Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) _ ℂ)))

/-- Truncation defect in `[b, H]`. -/
def defB : Mat Na Nb :=
  ((Nb : ℂ) + 1) • ((starRingEnd ℂ g) • ((ann Na * ann Na) ⊗ₖ topProj Nb) +
    (((Real.sqrt (2 * κcb) : ℝ) : ℂ) * εs) • ((1 : Matrix (Fin (Na + 1)) _ ℂ) ⊗ₖ topProj Nb))

/-- **`[a, H] = δa a + 2g a†b + √(2κa^c) εp − (truncation defect)`.** -/
theorem comm_a_H : ad (aM Na Nb) (Hm Na Nb δa δb κca κcb g εp εs) =
    (δa : ℂ) • aM Na Nb + (2 * g) • ((aM Na Nb)ᴴ * bM Na Nb) +
      (((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp) • 1 - defA Na Nb κca g εp := by
  have h1 : ad (ann Na) (ann Na * ann Na) = 0 := by simp only [ad]; noncomm_ring
  have h2 : ad (ann Na) (cre Na) = 1 - ((Na : ℂ) + 1) • topProj Na := ccr_trunc Na
  have h3 : ad (ann Na) (num Na) = ann Na := comm_ann_num Na
  have h4 : ad (ann Na) (cre Na * cre Na) =
      (2 : ℂ) • cre Na - ((Na : ℂ) + 1) • (topProj Na * cre Na) := comm_ann_cre_sq Na
  have h5 : ad (ann Na) (1 : Matrix (Fin (Na + 1)) _ ℂ) = 0 := ad_one _
  have h6 : ad (ann Na) (ann Na) = 0 := ad_self _
  rw [aM, Hm]
  simp only [ad_add, ad_smul, ad_kron_left, h1, h2, h3, h4, h5, h6, zero_kronecker, smul_zero,
    add_zero, zero_add, sub_kron, smul_kronecker, one_kronecker_one, defA, bM,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one, aM]
  module

/-- **`[b, H] = δb b + g* a² + √(2κb^c) εs − (truncation defect)`.** -/
theorem comm_b_H : ad (bM Na Nb) (Hm Na Nb δa δb κca κcb g εp εs) =
    (δb : ℂ) • bM Na Nb + (starRingEnd ℂ g) • (aM Na Nb * aM Na Nb) +
      (((Real.sqrt (2 * κcb) : ℝ) : ℂ) * εs) • 1 - defB Na Nb κcb g εs := by
  have h1 : ad (ann Nb) (ann Nb) = 0 := ad_self _
  have h2 : ad (ann Nb) (cre Nb) = 1 - ((Nb : ℂ) + 1) • topProj Nb := ccr_trunc Nb
  have h3 : ad (ann Nb) (num Nb) = ann Nb := comm_ann_num Nb
  have h5 : ad (ann Nb) (1 : Matrix (Fin (Nb + 1)) _ ℂ) = 0 := ad_one _
  have hl : ∀ (A : Matrix (Fin (Na + 1)) (Fin (Na + 1)) ℂ),
      ad ((1 : Matrix (Fin (Na + 1)) _ ℂ) ⊗ₖ ann Nb) (A ⊗ₖ (1 : Matrix (Fin (Nb + 1)) _ ℂ)) = 0 := by
    intro A; rw [ad_kron_right, h5, kronecker_zero]
  rw [bM, Hm]
  simp only [ad_add, ad_smul, ad_kron_right, h1, h2, h3, h5, kronecker_zero, smul_zero,
    add_zero, zero_add, kron_sub, kronecker_smul, one_kronecker_one, defB, aM,
    ← mul_kronecker_mul, one_mul, mul_one]
  module

/-! ### Lift to the Hilbert space and the Heisenberg equations of motion -/

/-- Operators on the cavity system. -/
abbrev op (M : Mat Na Nb) : cavSys Na Nb →L[ℂ] cavSys Na Nb := Matrix.toEuclideanCLM (𝕜 := ℂ) M

lemma op_sub (A B : Mat Na Nb) : op Na Nb (A - B) = op Na Nb A - op Na Nb B :=
  map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
lemma op_add (A B : Mat Na Nb) : op Na Nb (A + B) = op Na Nb A + op Na Nb B :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
lemma op_smul (c : ℂ) (A : Mat Na Nb) : op Na Nb (c • A) = c • op Na Nb A :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) c A
lemma op_one : op Na Nb (1 : Mat Na Nb) = 1 := map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))
lemma op_mul (A B : Mat Na Nb) : op Na Nb (A * B) = op Na Nb A * op Na Nb B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
lemma op_ad (X M : Mat Na Nb) :
    op Na Nb (ad X M) = op Na Nb X * op Na Nb M - op Na Nb M * op Na Nb X := by
  rw [ad, op_sub, op_mul, op_mul]

/-- State at time `t` under SI Eq. (1): `ψ(t) = exp(−itH) ψ` (Postulate 2). -/
abbrev ψt (ψ : PureState (cavSys Na Nb)) (t : ℝ) : PureState (cavSys Na Nb) :=
  (hamEvolution (Hobs Na Nb δa δb κca κcb g εp εs) t).evolvePure ψ

lemma heis_matrix (ψ : PureState (cavSys Na Nb)) (X : Mat Na Nb) (t : ℝ) :
    HasDerivAt (fun s => cmean (ψt Na Nb δa δb κca κcb g εp εs ψ s) (op Na Nb X))
      (-I * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t)
        (op Na Nb (ad X (Hm Na Nb δa δb κca κcb g εp εs)))) t := by
  have h := heisenberg_mean (Hobs Na Nb δa δb κca κcb g εp εs) (op Na Nb X) ψ t
  convert h using 1
  rw [← cmean_smul]
  congr 1
  change -I • op Na Nb (ad X (Hm Na Nb δa δb κca κcb g εp εs)) =
    I • (op Na Nb (Hm Na Nb δa δb κca κcb g εp εs) * op Na Nb X -
      op Na Nb X * op Na Nb (Hm Na Nb δa δb κca κcb g εp εs))
  rw [op_ad]
  module

/-- **Heisenberg equation for the pump mode** (from Postulate 2 and SI Eq. (1)):
`d⟨a⟩/dt = −i(δa⟨a⟩ + 2g⟨a†b⟩ + √(2κa^c) εp) + i⟨D_a⟩`. -/
theorem heisenberg_a (ψ : PureState (cavSys Na Nb)) (t : ℝ) :
    HasDerivAt (fun s => cmean (ψt Na Nb δa δb κca κcb g εp εs ψ s) (op Na Nb (aM Na Nb)))
      (-I * ((δa : ℂ) * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (aM Na Nb)) +
          2 * g * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t)
            (op Na Nb ((aM Na Nb)ᴴ * bM Na Nb)) +
          ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp) +
        I * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (defA Na Nb κca g εp))) t := by
  convert heis_matrix Na Nb δa δb κca κcb g εp εs ψ (aM Na Nb) t using 1
  rw [comm_a_H]
  rw [op_sub, op_add, op_add, op_smul, op_smul, op_smul, op_one]
  rw [cmean_sub, cmean_add, cmean_add, cmean_smul, cmean_smul, cmean_smul, cmean_one]
  ring

/-- **Heisenberg equation for the SH mode**:
`d⟨b⟩/dt = −i(δb⟨b⟩ + g*⟨a²⟩ + √(2κb^c) εs) + i⟨D_b⟩`. -/
theorem heisenberg_b (ψ : PureState (cavSys Na Nb)) (t : ℝ) :
    HasDerivAt (fun s => cmean (ψt Na Nb δa δb κca κcb g εp εs ψ s) (op Na Nb (bM Na Nb)))
      (-I * ((δb : ℂ) * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (bM Na Nb)) +
          (starRingEnd ℂ g) * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t)
            (op Na Nb (aM Na Nb * aM Na Nb)) +
          ((Real.sqrt (2 * κcb) : ℝ) : ℂ) * εs) +
        I * cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (defB Na Nb κcb g εs))) t := by
  convert heis_matrix Na Nb δa δb κca κcb g εp εs ψ (bM Na Nb) t using 1
  rw [comm_b_H]
  rw [op_sub, op_add, op_add, op_smul, op_smul, op_smul, op_one]
  rw [cmean_sub, cmean_add, cmean_add, cmean_smul, cmean_smul, cmean_smul, cmean_one]
  ring

end

end P2009_13029.Ham
