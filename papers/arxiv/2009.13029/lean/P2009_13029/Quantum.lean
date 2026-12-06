/-
Quantum input–output layer for arXiv:2009.13029 (Supplemental Information, Eqs. (4)–(6)).

The linear part of the coupled-mode model (S5a) together with an input–output relation is the
steady-state scattering of one waveguide photon by a cavity with waveguide coupling `κ_ca` and
intrinsic loss `κ_a − κ_ca` (material + radiation, Suppl. p. 9). That scattering is the unitary
`QPPhotonics.Cavity.S`, i.e. a `AxQM.Evolution` (Postulate 2) of the single-excitation
two-port system (Postulate 1); port detection probabilities are `PureState.expectation` of port
projectors (Born rule). A coherent drive `ε_p` is scattered amplitude-by-amplitude by the same `S`
(linearity), so classical output amplitudes are `S · ε_p`.

From the postulates this file derives
* the corrected Eq. (5c), `ε_out = ε_p + i√(2κ_ca) α_a` (`εOut_eq_S`), and the power balance
  `|ε_p|² = |ε_out|² + 2(κ_a − κ_ca)|α_a|²` (`power_balance_from_postulates`);
* that the printed Eq. (5c) cannot come from any Postulate-2 evolution (`printedS5c_not_evolution`);
* the intracavity power `|α_a|²` used in (S7) from the Born loss probability (`normSq_αa_traced`),
  hence the SH output power of (S7) and the efficiency formula (S9)/(S10) on the postulate trace
  (`PSHG_traced`, then `ηSHG_eq`).
The χ(2) conversion step (S5b) itself is the classical coupled-mode equation (c-number replacement,
ledger row 1).
-/
import P2009_13029.CMT
import QPPhotonics.Cavity

namespace P2009_13029

open Complex AxQM QPPhotonics QPPhotonics.Cavity

noncomputable section

/-- Waveguide and intrinsic-loss amplitude rates `a = √κ_ca`, `b = √(κ_a − κ_ca)`. -/
lemma sq_add_sq_rates {κa κca : ℝ} (hca : 0 ≤ κca) (hle : κca ≤ κa) :
    Real.sqrt κca ^ 2 + Real.sqrt (κa - κca) ^ 2 = κa := by
  rw [Real.sq_sqrt hca, Real.sq_sqrt (by linarith)]; ring

/-- The cavity of Suppl. Eq. (5a) as a Postulate-2 evolution (ports: waveguide, loss bath). -/
def cavityEvolution (δa κa κca : ℝ) (hκ : 0 < κa) (hca : 0 ≤ κca) (hle : κca ≤ κa) :
    Evolution (modeSystem 2) :=
  evolution δa (Real.sqrt κca) (Real.sqrt (κa - κca)) (by rw [sq_add_sq_rates hca hle]; exact hκ)

lemma den_rates {δa κa κca : ℝ} (hca : 0 ≤ κca) (hle : κca ≤ κa) :
    den δa (Real.sqrt κca ^ 2 + Real.sqrt (κa - κca) ^ 2) = (-I * δa - κa : ℂ) := by
  rw [sq_add_sq_rates hca hle, den]

/-- Corrected Eq. (5c) from the postulates: in the non-depleted steady state of (5a), the
phase-consistent output amplitude `ε_out = ε_p + i√(2κ_ca) α_a` is the reflection amplitude of the
unitary scattering matrix times `ε_p`. -/
theorem εOut_eq_S {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca) (hle : κca ≤ κa) {αa εp : ℂ}
    (h : rhsA0 δa κa κca αa εp = 0) :
    εOut κca εp αa = S δa (Real.sqrt κca) (Real.sqrt (κa - κca)) 0 0 * εp := by
  rw [(steadyA_iff hκ.ne' αa εp).1 h]
  have hD := denom_ne_zero (δ := δa) hκ.ne'
  simp only [εOut, S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
    Matrix.cons_val_fin_one, den_rates hca hle]
  have hs : ((Real.sqrt (2 * κca) : ℝ) : ℂ) ^ 2 = 2 * κca := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have ha : ((Real.sqrt κca ^ 2 : ℝ) : ℂ) = κca := by rw [Real.sq_sqrt hca]
  rw [ha]
  generalize ((Real.sqrt (2 * κca) : ℝ) : ℂ) = s at hs ⊢
  generalize (-I * (δa : ℂ) - κa) = D at hD ⊢
  have e : I * s * (-(I * s * εp) / D) = 2 * κca * εp / D := by
    rw [show I * s * (-(I * s * εp) / D) = -(I ^ 2) * s ^ 2 * εp / D by ring, I_sq, hs]; ring
  rw [e]
  field_simp

lemma sqrt_two_mul_sqrt_two_mul (x y : ℝ) :
    Real.sqrt (2 * x) * Real.sqrt (2 * y) = 2 * (Real.sqrt y * Real.sqrt x) := by
  rw [Real.sqrt_mul (by norm_num) x, Real.sqrt_mul (by norm_num) y]
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (Real.sqrt x * Real.sqrt y) * h2

/-- Loss-port amplitude: the intrinsic-loss output `i√(2(κ_a − κ_ca)) α_a` is the loss amplitude
of the scattering matrix times `ε_p`. -/
theorem lossAmp_eq_S {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca) (hle : κca ≤ κa) {αa εp : ℂ}
    (h : rhsA0 δa κa κca αa εp = 0) :
    I * ((Real.sqrt (2 * (κa - κca)) : ℝ) : ℂ) * αa =
      S δa (Real.sqrt κca) (Real.sqrt (κa - κca)) 1 0 * εp := by
  rw [(steadyA_iff hκ.ne' αa εp).1 h]
  have hD := denom_ne_zero (δ := δa) hκ.ne'
  simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, den_rates hca hle]
  have hp : ((Real.sqrt (2 * (κa - κca)) : ℝ) : ℂ) * ((Real.sqrt (2 * κca) : ℝ) : ℂ) =
      2 * ((Real.sqrt κca * Real.sqrt (κa - κca) : ℝ) : ℂ) := by
    rw [← ofReal_mul, sqrt_two_mul_sqrt_two_mul]; push_cast; ring
  generalize (-I * (δa : ℂ) - κa) = D at hD ⊢
  rw [show I * ((Real.sqrt (2 * (κa - κca)) : ℝ) : ℂ) *
      (-(I * ((Real.sqrt (2 * κca) : ℝ) : ℂ) * εp) / D) =
      -(I ^ 2) * (((Real.sqrt (2 * (κa - κca)) : ℝ) : ℂ) * ((Real.sqrt (2 * κca) : ℝ) : ℂ)) * εp / D
      by ring, I_sq, hp]
  ring

/-- **Corrected Eq. (5c), power form, from the postulates**: in the non-depleted steady state,
`|ε_p|² = |ε_out|² + 2(κ_a − κ_ca)|α_a|²` (input photon flux = reflected + intrinsically lost),
obtained from photon-number conservation of the Postulate-2 evolution `cavityEvolution`. -/
theorem power_balance_from_postulates {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca)
    (hle : κca ≤ κa) {αa εp : ℂ} (h : rhsA0 δa κa κca αa εp = 0) :
    normSq εp = normSq (εOut κca εp αa) + 2 * (κa - κca) * normSq αa := by
  have hc := refl_add_loss (δ := δa) (by rw [sq_add_sq_rates hca hle]; exact hκ)
  rw [εOut_eq_S hκ hca hle h]
  have hl : 2 * (κa - κca) * normSq αa =
      normSq (S δa (Real.sqrt κca) (Real.sqrt (κa - κca)) 1 0 * εp) := by
    rw [← lossAmp_eq_S hκ hca hle h, normSq_mul, normSq_mul, normSq_I,
      normSq_ofReal_sqrt (by linarith)]
    ring
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq] at hc
  rw [hl, normSq_mul, normSq_mul]
  linear_combination (-(normSq εp)) * hc

/-- Reflected power = Born reflection probability × input power (Born rule on the evolved
waveguide photon). -/
theorem reflected_power_eq_born {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca) (hle : κca ≤ κa)
    {αa εp : ℂ} (h : rhsA0 δa κa κca αa εp = 0) :
    normSq (εOut κca εp αa) =
      ((cavityEvolution δa κa κca hκ hca hle).evolvePure (port 0)).expectation (portObs 0) *
        normSq εp := by
  rw [cavityEvolution, expectation_evolution_port, εOut_eq_S hκ hca hle h, normSq_mul,
    normSq_eq_norm_sq]

/-- Intrinsic-loss power = Born loss probability × input power. -/
theorem loss_power_eq_born {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca) (hle : κca ≤ κa)
    {αa εp : ℂ} (h : rhsA0 δa κa κca αa εp = 0) :
    2 * (κa - κca) * normSq αa =
      ((cavityEvolution δa κa κca hκ hca hle).evolvePure (port 0)).expectation (portObs 1) *
        normSq εp := by
  rw [cavityEvolution, expectation_evolution_port, ← normSq_eq_norm_sq, ← normSq_mul,
    ← lossAmp_eq_S hκ hca hle h, normSq_mul, normSq_mul, normSq_I,
    normSq_ofReal_sqrt (by linarith)]
  ring

/-- **The printed Eq. (5c) is incompatible with Postulate 2**: at resonance, in the non-depleted
steady state, no unitary evolution of the waveguide/loss single-photon system has reflection
amplitude `ε_out^printed / ε_p` (it would reflect more power than is incident). -/
theorem printedS5c_not_evolution {κa κca : ℝ} (hκ : 0 < κa) (hca : 0 < κca) {αa εp : ℂ}
    (hε : εp ≠ 0) (hA : rhsA0 0 κa κca αa εp = 0) :
    ¬ ∃ E : Evolution (modeSystem 2),
        amp (E.evolvePure (port 0)) 0 * εp = εOutPrinted κca εp αa := by
  rintro ⟨E, hE⟩
  have hlt := printedS5c_reflects_more hκ.ne' hca hε hA
  rw [← hE, normSq_mul, normSq_eq_norm_sq (amp (E.evolvePure (port 0)) 0)] at hlt
  have h1 := norm_evolvePure_apply_le_one E (port 0) 0
  have h0 : 0 ≤ normSq εp := normSq_nonneg _
  have h2 : ‖amp (E.evolvePure (port 0)) 0‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (amp (E.evolvePure (port 0)) 0)
    nlinarith
  nlinarith

/-- `|S₁₀|²` explicitly: `4κ_ca(κ_a − κ_ca)/(δ_a² + κ_a²)`. -/
lemma normSq_S10 {δa κa κca : ℝ} (hca : 0 ≤ κca) (hle : κca ≤ κa) :
    normSq (S δa (Real.sqrt κca) (Real.sqrt (κa - κca)) 1 0) =
      4 * κca * (κa - κca) / (δa ^ 2 + κa ^ 2) := by
  simp only [S, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, den_rates hca hle]
  rw [normSq_div, normSq_mul, normSq_denom, normSq_ofReal]
  have h2 : normSq (2 : ℂ) = 4 := by simp; norm_num
  have hc' := Real.mul_self_sqrt hca
  have hi' := Real.mul_self_sqrt (show 0 ≤ κa - κca by linarith)
  rw [h2, show Real.sqrt κca * Real.sqrt (κa - κca) * (Real.sqrt κca * Real.sqrt (κa - κca)) =
    (Real.sqrt κca * Real.sqrt κca) * (Real.sqrt (κa - κca) * Real.sqrt (κa - κca)) by ring, hc', hi']
  ring

/-- Intracavity power of (S7) on the postulate trace: from the Born loss probability,
`|α_a|² = 2κ_ca|ε_p|²/(δ_a² + κ_a²)` (needs nonzero intrinsic loss, `κ_ca < κ_a`). -/
theorem normSq_αa_traced {δa κa κca : ℝ} (hκ : 0 < κa) (hca : 0 ≤ κca) (hlt : κca < κa)
    {αa εp : ℂ} (h : rhsA0 δa κa κca αa εp = 0) :
    normSq αa = 2 * κca * normSq εp / (δa ^ 2 + κa ^ 2) := by
  have hb := loss_power_eq_born hκ hca hlt.le h
  rw [cavityEvolution, expectation_evolution_port, ← normSq_eq_norm_sq, normSq_S10 hca hlt.le] at hb
  have hi : (κa - κca) ≠ 0 := by linarith
  have hd : (δa ^ 2 + κa ^ 2) ≠ 0 := by positivity
  field_simp at hb
  rw [eq_div_iff hd]
  linear_combination hb / 2

/-- Eq. (S7) on the postulate trace: SH output power equals the closed form `PSHG` with
`P_p = ħω_a|ε_p|²`, the intracavity power coming from `normSq_αa_traced`. -/
theorem PSHG_traced {ħ ωa ωb δa δb κa κb κca κcb : ℝ} (hħ : ħ ≠ 0) (hω : ωa ≠ 0)
    (hκa : 0 < κa) (hκb : κb ≠ 0) (hca : 0 ≤ κca) (hlt : κca < κa) (hcb : 0 ≤ κcb)
    {g αa αb εp : ℂ} (hA : rhsA0 δa κa κca αa εp = 0) (hB : rhsB δb κb g αa αb = 0) :
    ħ * ωb * normSq (εSHG κcb αb) =
      PSHG ħ ωa ωb δa δb κa κb κca κcb (normSq g) (ħ * ωa * normSq εp) := by
  have h1 : (δa ^ 2 + κa ^ 2) ≠ 0 := by positivity
  have h2 : (δb ^ 2 + κb ^ 2) ≠ 0 := by positivity
  rw [PSHG_eq_alpha hκb hcb hB, normSq_αa_traced hκa hca hlt hA, PSHG]
  field_simp
  ring

/-- **Headline (S9)/(S10), main Eq. (1), on the postulate trace**: at resonance, with
`κ = ω/(2Q)`, `κ^c = ω/(2Q^c)`, the physical conversion efficiency `P_SHG/P_p²` (SH power from (5d),
pump power `P_p = ħω_a|ε_p|²`) equals `64/(ħω_a⁴)|g|²Q_a²Q_b η_c`, with the intracavity power taken from
the Born loss probability of the Postulate-2 cavity evolution. Needs `Q_a < Q^c_a` (nonzero
intrinsic loss). -/
theorem ηSHG_traced {ħ ωa ωb Qa Qb Qca Qcb : ℝ} (hħ : ħ ≠ 0) (hωa : 0 < ωa) (hωb : 0 < ωb)
    (hQa : 0 < Qa) (hQb : 0 < Qb) (hQca : 0 < Qca) (hQcb : 0 < Qcb) (hlt : Qa < Qca)
    {g αa αb εp : ℂ} (hε : εp ≠ 0)
    (hA : rhsA0 0 (ωa / (2 * Qa)) (ωa / (2 * Qca)) αa εp = 0)
    (hB : rhsB 0 (ωb / (2 * Qb)) g αa αb = 0) :
    ħ * ωb * normSq (εSHG (ωb / (2 * Qcb)) αb) / (ħ * ωa * normSq εp) ^ 2 =
      64 / (ħ * ωa ^ 4) * normSq g * Qa ^ 2 * Qb * ((Qa / Qca) ^ 2 * (Qb / Qcb)) := by
  have hka : 0 < ωa / (2 * Qa) := by positivity
  have hca : 0 ≤ ωa / (2 * Qca) := by positivity
  have hlt' : ωa / (2 * Qca) < ωa / (2 * Qa) :=
    div_lt_div_of_pos_left hωa (by positivity) (by linarith)
  have hkb : ωb / (2 * Qb) ≠ 0 := by positivity
  have hcb : 0 ≤ ωb / (2 * Qcb) := by positivity
  have hP : ħ * ωa * normSq εp ≠ 0 :=
    mul_ne_zero (mul_ne_zero hħ hωa.ne') ((normSq_pos.mpr hε).ne')
  rw [PSHG_traced hħ hωa.ne' hka hkb hca hlt' hcb hA hB]
  exact ηSHG_eq hħ hωa.ne' hωb.ne' hQa.ne' hQb.ne' hQca.ne' hQcb.ne' hP

end

end P2009_13029
