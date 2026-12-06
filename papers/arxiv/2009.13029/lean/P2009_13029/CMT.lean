/-
arXiv:2009.13029 (Ateshian, Choi, Heuck, Englund), "Terahertz light sources by
electronic-oscillator-driven second harmonic generation in extreme-confinement cavities".
Supplemental Information, Section I (coupled-mode theory of doubly resonant SHG).

Scope: classical (c-number) coupled-mode theory, Mathlib only. The operator
Hamiltonian (S1) and the c-number replacement are not formalized here (ledger: UNDER-SPEC /
semiclassical approximation). Statement first, then proof, one lemma per paper step.
-/
import Mathlib

namespace P2009_13029

open Complex

noncomputable section

/-! ## Model: Eq. (S5) -/

/-- Right-hand side of Eq. (S5a): `dα_a/dt`. -/
def rhsA (δa κa κca : ℝ) (g αa αb εp : ℂ) : ℂ :=
  (-I * δa - κa) * αa - I * 2 * g * (starRingEnd ℂ αa) * αb + I * (Real.sqrt (2 * κca) : ℂ) * εp

/-- Right-hand side of Eq. (S5a) in the non-depleted-pump approximation (nonlinear term dropped). -/
def rhsA0 (δa κa κca : ℝ) (αa εp : ℂ) : ℂ :=
  (-I * δa - κa) * αa + I * (Real.sqrt (2 * κca) : ℂ) * εp

/-- Right-hand side of Eq. (S5b): `dα_b/dt`. -/
def rhsB (δb κb : ℝ) (g αa αb : ℂ) : ℂ :=
  (-I * δb - κb) * αb - I * (starRingEnd ℂ g) * αa ^ 2

/-- Eq. (S5d): SH output amplitude. -/
def εSHG (κcb : ℝ) (αb : ℂ) : ℂ := -(Real.sqrt (2 * κcb) : ℂ) * αb

/-- Eq. (S5c) as printed: reflected pump amplitude. -/
def εOutPrinted (κca : ℝ) (εp αa : ℂ) : ℂ := εp - (Real.sqrt (2 * κca) : ℂ) * αa

/-- Reflected pump amplitude with the phase convention that matches the `+ i√(2κ) ε` drive
in (S5a) (correction of (S5c)). -/
def εOut (κca : ℝ) (εp αa : ℂ) : ℂ := εp + I * (Real.sqrt (2 * κca) : ℂ) * αa

/-! ## Elementary lemmas -/

lemma denom_ne_zero {δ κ : ℝ} (hκ : κ ≠ 0) : (-I * δ - κ : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hκ this

lemma normSq_denom (δ κ : ℝ) : normSq (-I * δ - κ : ℂ) = δ ^ 2 + κ ^ 2 := by
  rw [normSq_apply]; simp; ring

lemma normSq_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : normSq ((Real.sqrt x : ℝ) : ℂ) = x := by
  rw [normSq_ofReal, Real.mul_self_sqrt hx]

/-! ## S6: non-depleted steady state -/

/-- Steady state of (S5a) without the nonlinear term. The paper's Eq. (S6) prints
`α_a = i√(2κ_ca) ε_p / (−iδ_a − κ_a)`; the correct root has the opposite sign. -/
theorem steadyA_iff {δa κa κca : ℝ} (hκ : κa ≠ 0) (αa εp : ℂ) :
    rhsA0 δa κa κca αa εp = 0 ↔
      αa = -(I * (Real.sqrt (2 * κca) : ℂ) * εp) / (-I * δa - κa) := by
  have hd := denom_ne_zero (δ := δa) hκ
  unfold rhsA0
  rw [eq_div_iff hd]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- The paper's printed (S6) root `i√(2κ_ca)ε_p/(−iδ_a−κ_a)` is not a steady state of (S5a)
(non-depleted) unless the drive vanishes. -/
theorem printedS6_not_steady {δa κa κca : ℝ} (hκ : κa ≠ 0) (hc : 0 < κca) {εp : ℂ}
    (hε : εp ≠ 0) :
    rhsA0 δa κa κca (I * (Real.sqrt (2 * κca) : ℂ) * εp / (-I * δa - κa)) εp ≠ 0 := by
  have hd := denom_ne_zero (δ := δa) hκ
  have hs : (Real.sqrt (2 * κca) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by linarith)).ne'
  unfold rhsA0
  rw [mul_div_cancel₀ _ hd]
  intro h
  have : (2 : ℂ) * (I * (Real.sqrt (2 * κca) : ℂ) * εp) = 0 := by linear_combination h
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, I_ne_zero, hs, hε, or_self] at this

/-- Steady state of (S5b) (exact; (S5b) has no approximation). Matches Eq. (S6). -/
theorem steadyB_iff {δb κb : ℝ} (hκ : κb ≠ 0) (g αa αb : ℂ) :
    rhsB δb κb g αa αb = 0 ↔ αb = I * starRingEnd ℂ g / (-I * δb - κb) * αa ^ 2 := by
  have hd := denom_ne_zero (δ := δb) hκ
  unfold rhsB
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- `|α_a|²` in the non-depleted steady state. -/
theorem normSq_αa {δa κa κca : ℝ} (hκ : κa ≠ 0) (hc : 0 ≤ κca) {αa εp : ℂ}
    (h : rhsA0 δa κa κca αa εp = 0) :
    normSq αa = 2 * κca * normSq εp / (δa ^ 2 + κa ^ 2) := by
  rw [(steadyA_iff hκ αa εp).1 h, normSq_div, normSq_neg, normSq_mul, normSq_mul,
    normSq_I, normSq_ofReal_sqrt (by linarith), normSq_denom]
  ring

/-! ## S7: SH output power (non-depleted) -/

/-- Eq. (S7), first equality: `P_SHG = ħω_b · 2|g|² κ_cb /(δ_b²+κ_b²) · |α_a|⁴`. -/
theorem PSHG_eq_alpha {ħ ωb δb κb κcb : ℝ} (hκ : κb ≠ 0) (hcb : 0 ≤ κcb) {g αa αb : ℂ}
    (h : rhsB δb κb g αa αb = 0) :
    ħ * ωb * normSq (εSHG κcb αb) =
      ħ * ωb * (2 * normSq g * κcb / (δb ^ 2 + κb ^ 2)) * normSq αa ^ 2 := by
  rw [(steadyB_iff hκ g αa αb).1 h]
  unfold εSHG
  rw [normSq_mul, normSq_neg, normSq_ofReal_sqrt (by linarith), normSq_mul, normSq_div,
    normSq_mul, normSq_I, normSq_conj, normSq_denom, map_pow]
  ring

/-- Eq. (S7), final form in terms of the input power `P_p = ħω_a|ε_p|²`. -/
theorem PSHG_eq_Pp {ħ ωa ωb δa δb κa κb κca κcb : ℝ} (hħ : ħ ≠ 0) (hω : ωa ≠ 0)
    (hκa : κa ≠ 0) (hκb : κb ≠ 0) (hca : 0 ≤ κca) (hcb : 0 ≤ κcb) {g αa αb εp : ℂ}
    (hA : rhsA0 δa κa κca αa εp = 0) (hB : rhsB δb κb g αa αb = 0) :
    ħ * ωb * normSq (εSHG κcb αb) =
      ħ * ωb * 2 * normSq g * κcb * 4 * κca ^ 2 /
        ((δb ^ 2 + κb ^ 2) * (δa ^ 2 + κa ^ 2) ^ 2) * (ħ * ωa * normSq εp) ^ 2 /
          (ħ ^ 2 * ωa ^ 2) := by
  have h1 : (δa ^ 2 + κa ^ 2) ≠ 0 := by positivity
  have h2 : (δb ^ 2 + κb ^ 2) ≠ 0 := by positivity
  rw [PSHG_eq_alpha hκb hcb hB, normSq_αa hκa hca hA]
  field_simp
  ring

/-! ## S8–S10: resonance, quality factors, conversion efficiency -/

/-- Non-depleted SH output power as a function of detunings (right side of (S7)). -/
def PSHG (ħ ωa ωb δa δb κa κb κca κcb gsq Pp : ℝ) : ℝ :=
  ħ * ωb * 2 * gsq * κcb * 4 * κca ^ 2 / ((δb ^ 2 + κb ^ 2) * (δa ^ 2 + κa ^ 2) ^ 2) * Pp ^ 2 /
    (ħ ^ 2 * ωa ^ 2)

/-- "The output power is maximized when δ_a = δ_b = 0" (S7 → S8). -/
theorem PSHG_le_resonant {ħ ωa ωb δa δb κa κb κca κcb gsq Pp : ℝ} (hħ : 0 < ħ) (hωb : 0 ≤ ωb)
    (hg : 0 ≤ gsq) (hcb : 0 ≤ κcb) (hκa : κa ≠ 0) (hκb : κb ≠ 0) :
    PSHG ħ ωa ωb δa δb κa κb κca κcb gsq Pp ≤ PSHG ħ ωa ωb 0 0 κa κb κca κcb gsq Pp := by
  unfold PSHG
  have hN : 0 ≤ ħ * ωb * 2 * gsq * κcb * 4 * κca ^ 2 := by positivity
  have hM : 0 ≤ Pp ^ 2 / (ħ ^ 2 * ωa ^ 2) := by positivity
  rw [mul_div_assoc _ (Pp ^ 2), mul_div_assoc _ (Pp ^ 2)]
  apply mul_le_mul_of_nonneg_right _ hM
  apply div_le_div_of_nonneg_left hN (by positivity)
  have ha : κa ^ 2 ≤ δa ^ 2 + κa ^ 2 := by nlinarith [sq_nonneg δa]
  have hb : κb ^ 2 ≤ δb ^ 2 + κb ^ 2 := by nlinarith [sq_nonneg δb]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  gcongr

/-- Eq. (S8)/(S9) with `Q = ω/(2κ)` and `Q^c = ω/(2κ^c)` (so `κ^c/κ = Q/Q^c`):
`P_SHG = 64/(ħω_a⁴) |g|² Q_a² Q_b η_c P_p²` with `η_c = (Q_a/Q^c_a)²(Q_b/Q^c_b)` (S10).
Note: the identity holds for any `ω_b`; `ω_b = 2ω_a` is not needed for (S9). -/
theorem PSHG_resonant_Q {ħ ωa ωb Qa Qb Qca Qcb gsq Pp : ℝ} (hħ : ħ ≠ 0) (hωa : ωa ≠ 0)
    (hωb : ωb ≠ 0) (hQa : Qa ≠ 0) (hQb : Qb ≠ 0) (hQca : Qca ≠ 0) (hQcb : Qcb ≠ 0) :
    PSHG ħ ωa ωb 0 0 (ωa / (2 * Qa)) (ωb / (2 * Qb)) (ωa / (2 * Qca)) (ωb / (2 * Qcb)) gsq Pp =
      64 / (ħ * ωa ^ 4) * gsq * Qa ^ 2 * Qb * ((Qa / Qca) ^ 2 * (Qb / Qcb)) * Pp ^ 2 := by
  unfold PSHG
  field_simp
  ring

/-- Non-depleted conversion efficiency `η_SHG ≡ P_SHG / P_p²` (Eq. (S9) and main-text Eq. (1)). -/
def ηSHG (ħ ωa gsq Qa Qb ηc : ℝ) : ℝ := 64 / (ħ * ωa ^ 4) * gsq * Qa ^ 2 * Qb * ηc

theorem ηSHG_eq {ħ ωa ωb Qa Qb Qca Qcb gsq Pp : ℝ} (hħ : ħ ≠ 0) (hωa : ωa ≠ 0)
    (hωb : ωb ≠ 0) (hQa : Qa ≠ 0) (hQb : Qb ≠ 0) (hQca : Qca ≠ 0) (hQcb : Qcb ≠ 0)
    (hP : Pp ≠ 0) :
    PSHG ħ ωa ωb 0 0 (ωa / (2 * Qa)) (ωb / (2 * Qb)) (ωa / (2 * Qca)) (ωb / (2 * Qcb)) gsq Pp /
        Pp ^ 2 = ηSHG ħ ωa gsq Qa Qb ((Qa / Qca) ^ 2 * (Qb / Qcb)) := by
  rw [PSHG_resonant_Q hħ hωa hωb hQa hQb hQca hQcb]
  unfold ηSHG
  field_simp

/-! ## Critical coupling ("maximized when κ^c = κ^m + κ^r") -/

/-- SH-mode factor `κ^c/κ²` with `κ = κ^c + L` (`L = κ^m + κ^r`) is maximized at `κ^c = L`. -/
theorem crit_b {x L : ℝ} (hx : 0 ≤ x) (hL : 0 < L) : x / (x + L) ^ 2 ≤ L / (L + L) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x - L), mul_nonneg hx hL.le, sq_nonneg (x + L)]

/-- FD-mode factor `(κ^c)²/κ⁴` is maximized at `κ^c = L` as well. -/
theorem crit_a {x L : ℝ} (hx : 0 ≤ x) (hL : 0 < L) :
    x ^ 2 / (x + L) ^ 4 ≤ L ^ 2 / (L + L) ^ 4 := by
  have h := crit_b hx hL
  have h0 : 0 ≤ x / (x + L) ^ 2 := by positivity
  have e1 : x ^ 2 / (x + L) ^ 4 = (x / (x + L) ^ 2) ^ 2 := by rw [div_pow, ← pow_mul]
  have e2 : L ^ 2 / (L + L) ^ 4 = (L / (L + L) ^ 2) ^ 2 := by rw [div_pow, ← pow_mul]
  rw [e1, e2]
  exact pow_le_pow_left₀ h0 h 2

/-! ## Frequency scaling (main text after Eq. (2)): `g ∝ ω_a³`, `η_SHG ∝ ω_a²` -/

/-- Eq. (2): `g = χ · √(ħ ω_a² ω_b / ε₀) · β̃ / √((λ_a/n_a)³)`. -/
def gCoupling (χ ħ ε0 β na ωa ωb lamA : ℝ) : ℝ :=
  χ * Real.sqrt (ħ * ωa ^ 2 * ωb / ε0) * β / Real.sqrt ((lamA / na) ^ 3)

/-- Scaling `ω_a ↦ tω_a` with `ω_b = 2ω_a` and the wavelength `λ_a ↦ λ_a/t` scales `g` by `t³`. -/
theorem gCoupling_scale {χ ħ ε0 β na ωa lamA t : ℝ}
    (hY : 0 < (lamA / na) ^ 3) (ht : 0 < t) :
    gCoupling χ ħ ε0 β na (t * ωa) (2 * (t * ωa)) (lamA / t) =
      t ^ 3 * gCoupling χ ħ ε0 β na ωa (2 * ωa) lamA := by
  unfold gCoupling
  have ht3 : 0 < t ^ 3 := by positivity
  have e1 : ħ * (t * ωa) ^ 2 * (2 * (t * ωa)) / ε0 = (t ^ 3) * (ħ * ωa ^ 2 * (2 * ωa) / ε0) := by
    ring
  have e2 : (lamA / t / na) ^ 3 = (lamA / na) ^ 3 / (t ^ 3) := by
    field_simp
  rw [e1, e2, Real.sqrt_mul ht3.le, Real.sqrt_div' _ ht3.le]
  have hs : Real.sqrt (t ^ 3) ≠ 0 := (Real.sqrt_pos.mpr ht3).ne'
  have hsY : Real.sqrt ((lamA / na) ^ 3) ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
  have hsq : Real.sqrt (t ^ 3) * Real.sqrt (t ^ 3) = t ^ 3 := Real.mul_self_sqrt ht3.le
  generalize Real.sqrt (ħ * ωa ^ 2 * (2 * ωa) / ε0) = A
  generalize Real.sqrt ((lamA / na) ^ 3) = B at hsY ⊢
  generalize Real.sqrt (t ^ 3) = T at hs hsq ⊢
  field_simp
  linear_combination (χ * A * β) * hsq

/-- Corollary with the vacuum wavelength `λ_a = 2πc/ω_a` (main text: "`ω_b, 1/λ_a ∝ ω_a`"). -/
theorem gCoupling_scale_freq {χ ħ ε0 β na c ωa t : ℝ} (hn : 0 < na)
    (hc : 0 < c) (hω : 0 < ωa) (ht : 0 < t) :
    gCoupling χ ħ ε0 β na (t * ωa) (2 * (t * ωa)) (2 * Real.pi * c / (t * ωa)) =
      t ^ 3 * gCoupling χ ħ ε0 β na ωa (2 * ωa) (2 * Real.pi * c / ωa) := by
  have e : 2 * Real.pi * c / (t * ωa) = 2 * Real.pi * c / ωa / t := by
    field_simp
  rw [e]
  exact gCoupling_scale (by have := Real.pi_pos; positivity) ht

/-- `η_SHG ∝ ω_a²` at fixed `Q`'s, `η_c`, material and overlap (since `g² ∝ ω_a⁶`). -/
theorem ηSHG_scale {ħ ωa gsq Qa Qb ηc t : ℝ} (hω : ωa ≠ 0) (ht : t ≠ 0) :
    ηSHG ħ (t * ωa) ((t ^ 3) ^ 2 * gsq) Qa Qb ηc = t ^ 2 * ηSHG ħ ωa gsq Qa Qb ηc := by
  unfold ηSHG
  by_cases hħ : ħ = 0
  · simp [hħ]
  field_simp

/-! ## Parametric (non-dissipative) conversion and photon balance -/

/-- Manley–Rowe for the lossless, undriven equations (S5a,b): if
`α_a' = −2i g α_a* α_b` and `α_b' = −i g* α_a²`, then `|α_a|² + 2|α_b|²` is conserved
(with `ω_b = 2ω_a`, so is the stored energy `ħω_a|α_a|² + ħω_b|α_b|²`). -/
theorem manleyRowe {g : ℂ} {αa αb : ℝ → ℂ}
    (ha : ∀ t, HasDerivAt αa (-(2 * I) * g * starRingEnd ℂ (αa t) * αb t) t)
    (hb : ∀ t, HasDerivAt αb (-I * starRingEnd ℂ g * αa t ^ 2) t) (s t : ℝ) :
    ‖αa s‖ ^ 2 + 2 * ‖αb s‖ ^ 2 = ‖αa t‖ ^ 2 + 2 * ‖αb t‖ ^ 2 := by
  have hd : ∀ x, HasDerivAt (fun y => ‖αa y‖ ^ 2 + 2 * ‖αb y‖ ^ 2) 0 x := by
    intro x
    have h1 := (ha x).norm_sq
    have h2 := ((hb x).norm_sq).const_mul 2
    convert h1.add h2 using 1
    simp only [Complex.inner]
    simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im, pow_two, re_ofNat,
      im_ofNat]
    ring
  have := is_const_of_deriv_eq_zero (f := fun y => ‖αa y‖ ^ 2 + 2 * ‖αb y‖ ^ 2)
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
  exact this s t

/-- Exact (depleted-pump) steady-state photon-flux balance, using the phase-consistent
output relation `ε_out = ε_p + i√(2κ_ca) α_a`:
`|ε_p|² − |ε_out|² = 2(κ_a − κ_ca)|α_a|² + 4κ_b|α_b|²`
(intrinsic FD loss + two pump photons per SH-mode photon lost at total rate `2κ_b`). -/
theorem photon_balance {δa δb κa κb κca : ℝ} (hca : 0 ≤ κca) {g αa αb εp : ℂ}
    (hA : rhsA δa κa κca g αa αb εp = 0) (hB : rhsB δb κb g αa αb = 0) :
    normSq εp - normSq (εOut κca εp αa) =
      2 * (κa - κca) * normSq αa + 4 * κb * normSq αb := by
  set s : ℝ := Real.sqrt (2 * κca) with hs
  have hs2 : s * s = 2 * κca := Real.mul_self_sqrt (by linarith)
  unfold rhsA at hA; unfold rhsB at hB; unfold εOut
  rw [← hs] at hA ⊢
  have hAr := congrArg Complex.re hA
  have hAi := congrArg Complex.im hA
  have hBr := congrArg Complex.re hB
  have hBi := congrArg Complex.im hB
  simp only [normSq_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, neg_re, neg_im, I_re, I_im,
    ofReal_re, ofReal_im, conj_re, conj_im, pow_two, zero_re, zero_im] at hAr hAi hBr hBi ⊢
  norm_num at hAr hAi hBr hBi ⊢
  linear_combination (2 * αa.re) * hAr + (2 * αa.im) * hAi + (4 * αb.re) * hBr +
    (4 * αb.im) * hBi - (αa.re * αa.re + αa.im * αa.im) * hs2

/-- (S5c) as printed is inconsistent with the drive convention of (S5a): at resonance, in the
non-depleted steady state, the printed reflected power exceeds the input power,
`|ε_out|² = |ε_p|² (1 + (2κ_ca/κ_a)²) > |ε_p|²` (a passive cavity would create energy). -/
theorem printedS5c_reflects_more {κa κca : ℝ} (hκ : κa ≠ 0) (hca : 0 < κca) {αa εp : ℂ}
    (hε : εp ≠ 0) (hA : rhsA0 0 κa κca αa εp = 0) :
    normSq εp < normSq (εOutPrinted κca εp αa) := by
  rw [(steadyA_iff hκ αa εp).1 hA]
  unfold εOutPrinted
  set s : ℝ := Real.sqrt (2 * κca) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have key : εp - (s : ℂ) * (-(I * (s : ℂ) * εp) / (-I * ((0 : ℝ) : ℂ) - κa)) =
      εp * (1 - I * ((s * s / κa : ℝ) : ℂ)) := by
    have hk : ((κa : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ
    simp only [ofReal_zero, mul_zero, zero_sub, neg_div_neg_eq, ofReal_div, ofReal_mul]
    rw [mul_div_assoc', eq_comm, mul_sub, mul_one, sub_right_inj, eq_div_iff hk]
    ring_nf
    rw [mul_inv_cancel_right₀ hk]
  rw [key, normSq_mul]
  have h1 : normSq (1 - I * ((s * s / κa : ℝ) : ℂ)) = 1 + (s * s / κa) ^ 2 := by
    rw [normSq_apply]; simp; ring
  rw [h1]
  have hp : 0 < normSq εp := normSq_pos.mpr hε
  have hq : 0 < (s * s / κa) ^ 2 := by
    have : s * s / κa ≠ 0 := div_ne_zero (by positivity) hκ
    positivity
  nlinarith

end

end P2009_13029
