/-
arXiv:2009.13029 — from the SI Eq. (1) Heisenberg equations to the coupled-mode equations (S5):
input–output (4), mean-field closure + Langevin damping (5), link to (S7) and power balance, and the
quantum Manley–Rowe law (exact on the truncated space).
-/
import P2009_13029.Hamiltonian

namespace P2009_13029.Ham

open Matrix Complex AxQM QPPhotonics QPPhotonics.Fock

open scoped Kronecker

noncomputable section

/-! ### Means of adjoints -/

lemma cmean_conjTranspose {Na Nb : ℕ} (ψ : PureState (cavSys Na Nb)) (M : Mat Na Nb) :
    cmean ψ (op Na Nb Mᴴ) = starRingEnd ℂ (cmean ψ (op Na Nb M)) := by
  unfold cmean op
  rw [show Mᴴ = star M from rfl, map_star, ContinuousLinearMap.star_eq_adjoint]
  have h : inner ℂ (show EuclideanSpace ℂ (Idx Na Nb) from ψ.vec)
      (ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
        (show EuclideanSpace ℂ (Idx Na Nb) from ψ.vec)) =
      inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) M (show EuclideanSpace ℂ (Idx Na Nb) from ψ.vec))
        (show EuclideanSpace ℂ (Idx Na Nb) from ψ.vec) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  exact h.trans (inner_conj_symm (𝕜 := ℂ) _ _).symm

/-! ### (5) Mean-field drifts and Langevin damping -/

/-- Hamiltonian (closed-system) drift of `⟨a⟩` under the coherent-state closure. -/
def driftA (δa κca : ℝ) (g εp α β : ℂ) : ℂ :=
  -I * ((δa : ℂ) * α + 2 * g * (starRingEnd ℂ α * β) + ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp)

/-- Hamiltonian (closed-system) drift of `⟨b⟩` under the coherent-state closure. -/
def driftB (δb κcb : ℝ) (g εs α β : ℂ) : ℂ :=
  -I * ((δb : ℂ) * β + starRingEnd ℂ g * α ^ 2 + ((Real.sqrt (2 * κcb) : ℝ) : ℂ) * εs)

/-- **Mean-field Heisenberg equation, pump mode.** Under the coherent-state factorization
`⟨a†b⟩ = ⟨a†⟩⟨b⟩` and a vanishing truncation-defect mean, the Postulate-2 dynamics of SI Eq. (1)
gives `d⟨a⟩/dt = driftA`. -/
theorem heisenberg_a_meanField (Na Nb : ℕ) (δa δb κca κcb : ℝ) (g εp εs : ℂ)
    (ψ : PureState (cavSys Na Nb)) (t : ℝ)
    (hfac : cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb ((aM Na Nb)ᴴ * bM Na Nb)) =
      cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (aM Na Nb)ᴴ) *
        cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (bM Na Nb)))
    (hdef : cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (defA Na Nb κca g εp)) = 0) :
    HasDerivAt (fun s => cmean (ψt Na Nb δa δb κca κcb g εp εs ψ s) (op Na Nb (aM Na Nb)))
      (driftA δa κca g εp
        (cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (aM Na Nb)))
        (cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (bM Na Nb)))) t := by
  convert heisenberg_a Na Nb δa δb κca κcb g εp εs ψ t using 1
  rw [hfac, hdef, cmean_conjTranspose]
  unfold driftA; ring

/-- **Mean-field Heisenberg equation, SH mode** (closure `⟨a²⟩ = ⟨a⟩²`). -/
theorem heisenberg_b_meanField (Na Nb : ℕ) (δa δb κca κcb : ℝ) (g εp εs : ℂ)
    (ψ : PureState (cavSys Na Nb)) (t : ℝ)
    (hfac : cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (aM Na Nb * aM Na Nb)) =
      cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (aM Na Nb)) ^ 2)
    (hdef : cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (defB Na Nb κcb g εs)) = 0) :
    HasDerivAt (fun s => cmean (ψt Na Nb δa δb κca κcb g εp εs ψ s) (op Na Nb (bM Na Nb)))
      (driftB δb κcb g εs
        (cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (aM Na Nb)))
        (cmean (ψt Na Nb δa δb κca κcb g εp εs ψ t) (op Na Nb (bM Na Nb)))) t := by
  convert heisenberg_b Na Nb δa δb κca κcb g εp εs ψ t using 1
  rw [hfac, hdef]
  unfold driftB; ring

/-- **Langevin damping reproduces (S5a)**: Hamiltonian drift `− κa α` equals the paper's (S5a)
right-hand side with the input phase `ε_p ↦ −ε_p` (SI Eq. (1) and (S5a) use opposite drive phases). -/
theorem langevinA_eq_rhsA (δa κa κca : ℝ) (g εp α β : ℂ) :
    driftA δa κca g εp α β - (κa : ℂ) * α = rhsA δa κa κca g α β (-εp) := by
  unfold driftA rhsA; ring

/-- **Langevin damping reproduces (S5b)** (no SH input, `ε_s = 0`). -/
theorem langevinB_eq_rhsB (δb κb κcb : ℝ) (g α β : ℂ) :
    driftB δb κcb g 0 α β - (κb : ℂ) * β = rhsB δb κb g α β := by
  unfold driftB rhsB; ring

/-- Undepleted-pump drift (nonlinear back-action dropped) reproduces `rhsA0`. -/
theorem langevinA0_eq_rhsA0 (δa κa κca : ℝ) (εp α β : ℂ) :
    driftA δa κca 0 εp α β - (κa : ℂ) * α = rhsA0 δa κa κca α (-εp) := by
  unfold driftA rhsA0; ring

/-- Drive-phase finding: SI Eq. (1) drives `⟨a⟩` with `−i√(2κa^c) ε_p`, while (S5a) prints
`+ i√(2κa^c) ε_p`; they differ unless `ε_p = 0` or `κa^c = 0`. -/
theorem drive_phase_eq1_vs_S5a {κca : ℝ} (hc : 0 < κca) {εp : ℂ} (hε : εp ≠ 0) :
    driftA 0 κca 0 εp 0 0 ≠ I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp := by
  unfold driftA
  intro h
  have hs : ((Real.sqrt (2 * κca) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
  have h0 : (2 : ℂ) * I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp = 0 := by linear_combination -h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs) hε h0

/-- The printed (S6) pump amplitude `α_a = i√(2κa^c) ε_p/(−iδ_a − κ_a)` IS the stationary point of the
SI Eq. (1) mean-field + Langevin equation (undepleted pump): (S6) agrees with Eq. (1), and the
sign conflict of ledger row 3 sits in the drive phase printed in (S5a). -/
theorem printedS6_is_eq1_steady {δa κa κca : ℝ} (hκ : κa ≠ 0) (εp β : ℂ) :
    driftA δa κca 0 εp (I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp / (-I * δa - κa)) β -
      (κa : ℂ) * (I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp / (-I * δa - κa)) = 0 := by
  have hd := denom_ne_zero (δ := δa) hκ
  have h1 : (-I * δa - κa : ℂ) * (-I * δa - κa)⁻¹ = 1 := mul_inv_cancel₀ hd
  unfold driftA
  simp only [div_eq_mul_inv]
  linear_combination (I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp) * h1

/-- Stationary Langevin means satisfy the paper's steady-state equations (S5a,b) = 0. -/
theorem stationary_S5 {δa δb κa κb κca κcb : ℝ} {g εp α β : ℂ}
    (hA : driftA δa κca g εp α β - (κa : ℂ) * α = 0)
    (hB : driftB δb κcb g 0 α β - (κb : ℂ) * β = 0) :
    rhsA δa κa κca g α β (-εp) = 0 ∧ rhsB δb κb g α β = 0 :=
  ⟨by rw [← langevinA_eq_rhsA]; exact hA, by rw [← langevinB_eq_rhsB]; exact hB⟩

/-- **(S7) from the Hamiltonian chain**: stationary SH mean (from SI Eq. (1) + Langevin damping)
and the paper's undepleted-pump step give the (S7) output power in terms of `P_p = ħω_a|ε_p|²`. -/
theorem PSHG_from_hamiltonian {ħ ωa ωb δa δb κa κb κca κcb : ℝ} (hħ : ħ ≠ 0) (hω : ωa ≠ 0)
    (hκa : κa ≠ 0) (hκb : κb ≠ 0) (hca : 0 ≤ κca) (hcb : 0 ≤ κcb) {g εp α β : ℂ}
    (hA0 : driftA δa κca 0 εp α β - (κa : ℂ) * α = 0)
    (hB : driftB δb κcb g 0 α β - (κb : ℂ) * β = 0) :
    ħ * ωb * normSq (εSHG κcb β) =
      ħ * ωb * 2 * normSq g * κcb * 4 * κca ^ 2 /
        ((δb ^ 2 + κb ^ 2) * (δa ^ 2 + κa ^ 2) ^ 2) * (ħ * ωa * normSq εp) ^ 2 /
          (ħ ^ 2 * ωa ^ 2) := by
  have h := PSHG_eq_Pp (ħ := ħ) (ωb := ωb) (δb := δb) (κcb := κcb) hħ hω hκa hκb hca hcb
    (by rw [← langevinA0_eq_rhsA0 δa κa κca εp α β]; exact hA0)
    (by rw [← langevinB_eq_rhsB δb κb κcb g α β]; exact hB)
  rwa [normSq_neg] at h

/-- **(S7) from a state evolving under SI Eq. (1)** (Postulate 2 → Heisenberg → mean field):
if the SH mean is Langevin-stationary (`d⟨b⟩/dt` from the Hamiltonian balances the damping `κb⟨b⟩`),
under the closure `⟨a²⟩ = ⟨a⟩²`, vanishing defect mean, no SH input, and the undepleted pump step,
the SH output power is the (S7) expression. -/
theorem PSHG_from_state (Na Nb : ℕ) (δa δb κca κcb : ℝ) (g εp : ℂ) (ψ : PureState (cavSys Na Nb))
    (t : ℝ) {ħ ωa ωb κa κb : ℝ} (hħ : ħ ≠ 0) (hω : ωa ≠ 0) (hκa : κa ≠ 0) (hκb : κb ≠ 0)
    (hca : 0 ≤ κca) (hcb : 0 ≤ κcb)
    (hfac : cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (aM Na Nb * aM Na Nb)) =
      cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (aM Na Nb)) ^ 2)
    (hdef : cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (defB Na Nb κcb g 0)) = 0)
    (hstat : deriv (fun s => cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ s) (op Na Nb (bM Na Nb))) t -
      (κb : ℂ) * cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (bM Na Nb)) = 0)
    (hA0 : driftA δa κca 0 εp (cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (aM Na Nb)))
        (cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (bM Na Nb))) -
      (κa : ℂ) * cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (aM Na Nb)) = 0) :
    ħ * ωb * normSq (εSHG κcb (cmean (ψt Na Nb δa δb κca κcb g εp 0 ψ t) (op Na Nb (bM Na Nb)))) =
      ħ * ωb * 2 * normSq g * κcb * 4 * κca ^ 2 /
        ((δb ^ 2 + κb ^ 2) * (δa ^ 2 + κa ^ 2) ^ 2) * (ħ * ωa * normSq εp) ^ 2 /
          (ħ ^ 2 * ωa ^ 2) := by
  have hd := heisenberg_b_meanField Na Nb δa δb κca κcb g εp 0 ψ t hfac hdef
  rw [hd.deriv] at hstat
  exact PSHG_from_hamiltonian hħ hω hκa hκb hca hcb hA0 hstat

/-! ### (4) Input–output in the SI Eq. (1) phase convention -/

/-- Reflected pump amplitude consistent with SI Eq. (1): `ε_out = ε_p − i√(2κa^c) α_a`. -/
def εOutH (κca : ℝ) (εp α : ℂ) : ℂ := εp - I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * α

/-- It is the corrected (S5c) of the CMT convention under `ε_p ↦ −ε_p`. -/
theorem εOutH_eq (κca : ℝ) (εp α : ℂ) : εOutH κca εp α = -εOut κca (-εp) α := by
  unfold εOutH εOut; ring

/-- **Power balance from the Hamiltonian chain**: for the stationary (undepleted) Langevin mean,
`|ε_p|² = |ε_out|² + 2(κa − κa^c)|α_a|²` — the foundation-ax unitarity result
`power_balance_from_postulates`, transported to the SI Eq. (1) convention. -/
theorem power_balance_hamiltonian {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca) (hle : κca ≤ κa)
    {εp α β : ℂ} (hA0 : driftA δa κca 0 εp α β - (κa : ℂ) * α = 0) :
    normSq εp = normSq (εOutH κca εp α) + 2 * (κa - κca) * normSq α := by
  have h := power_balance_from_postulates hκ hca hle
    (by rw [← langevinA0_eq_rhsA0 δa κa κca εp α β]; exact hA0)
  rw [normSq_neg] at h
  rw [εOutH_eq, normSq_neg]; exact h

/-! ### Quantum Manley–Rowe law (exact on the truncated space) -/

lemma ad_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (X A B : Matrix ι ι ℂ) :
    ad X (A * B) = ad X A * B + A * ad X B := by
  simp only [ad]; noncomm_ring

lemma ad_add_left {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y M : Matrix ι ι ℂ) :
    ad (X + Y) M = ad X M + ad Y M := by
  simp only [ad]; noncomm_ring

lemma ad_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (X M : Matrix ι ι ℂ) (c : ℂ) :
    ad (c • X) M = c • ad X M := by
  simp only [ad, smul_mul_assoc, mul_smul_comm, smul_sub]

lemma ad_num_ann (N : ℕ) : ad (num N) (ann N) = (-1 : ℂ) • ann N := by
  have h := comm_ann_num N
  have e : num N * ann N - ann N * num N = -(ann N * num N - num N * ann N) := by abel
  simp only [ad]; rw [e, h, neg_one_smul]

lemma ad_num_cre (N : ℕ) : ad (num N) (cre N) = cre N := comm_num_cre N

lemma ad_num_ann_sq (N : ℕ) : ad (num N) (ann N * ann N) = (-2 : ℂ) • (ann N * ann N) := by
  rw [ad_mul, ad_num_ann, smul_mul_assoc, mul_smul_comm, ← add_smul]; norm_num

lemma ad_num_cre_sq (N : ℕ) : ad (num N) (cre N * cre N) = (2 : ℂ) • (cre N * cre N) := by
  rw [ad_mul, ad_num_cre, two_smul]

/-- `N_a + 2 N_b = a†a + 2 b†b`. -/
def NMR (Na Nb : ℕ) : Mat Na Nb :=
  num Na ⊗ₖ (1 : Matrix (Fin (Nb + 1)) _ ℂ) + (2 : ℂ) • ((1 : Matrix (Fin (Na + 1)) _ ℂ) ⊗ₖ num Nb)

theorem NMR_eq_modes (Na Nb : ℕ) :
    NMR Na Nb = (aM Na Nb)ᴴ * aM Na Nb + (2 : ℂ) • ((bM Na Nb)ᴴ * bM Na Nb) := by
  rw [aM_conj, bM_conj, NMR, aM, bM, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

/-- `[a†a + 2b†b, H] = 0` when the waveguide drives are off (`ε_p = ε_s = 0`). -/
theorem comm_NMR_H (Na Nb : ℕ) (δa δb κca κcb : ℝ) (g : ℂ) :
    ad (NMR Na Nb) (Hm Na Nb δa δb κca κcb g 0 0) = 0 := by
  have z1 : ∀ N, ad (num N) (num N) = 0 := fun N => ad_self _
  have z2 : ∀ N, ad (num N) (1 : Matrix (Fin (N + 1)) _ ℂ) = 0 := fun N => ad_one _
  have z3 : ∀ N, ad (1 : Matrix (Fin (N + 1)) _ ℂ) (num N) = 0 := fun N => by simp [ad]
  rw [NMR, Hm]
  simp only [map_zero, zero_smul, smul_zero, add_zero, ad_add, ad_smul, ad_add_left,
    ad_smul_left, ad_kron_left, ad_kron_right, z1, z2, ad_num_ann, ad_num_cre, ad_num_ann_sq,
    ad_num_cre_sq, zero_kronecker, kronecker_zero, smul_kronecker, kronecker_smul, zero_add]
  module

/-- **Quantum Manley–Rowe law**: with the drives off, `⟨a†a + 2b†b⟩` is conserved by the SI Eq. (1)
dynamics (Postulate 2), exactly, at every truncation. -/
theorem manleyRowe_quantum (Na Nb : ℕ) (δa δb κca κcb : ℝ) (g : ℂ)
    (ψ : PureState (cavSys Na Nb)) (t : ℝ) :
    HasDerivAt (fun s => cmean (ψt Na Nb δa δb κca κcb g 0 0 ψ s) (op Na Nb (NMR Na Nb))) 0 t := by
  convert heis_matrix Na Nb δa δb κca κcb g 0 0 ψ (NMR Na Nb) t using 1
  rw [comm_NMR_H]; simp [op, cmean]
  exact inner_zero_right _

end

end P2009_13029.Ham
