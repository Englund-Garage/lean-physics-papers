/-
arXiv:2306.09216 ("Quantum Tree Networks"): overhead scaling
(Sec. IV Eqs. 5–6, the k = 4 examples, Appendix C `a_k < √k`).
-/
import Mathlib

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics

namespace Arxiv2306_09216.Scaling

/-- Eq. (5): with `N_swap = 2(aⁿ - 1)/(a - 1)` (Eq. 4) and `ε₀ = ε`, the exact requirement is
`t(n) = log₁₀ N_swap`. For `a > 1`, `t(n) - n log₁₀ a → log₁₀(2/(a-1))` and
`t(n) / (n log₁₀ a) → 1`: this is the precise content of `t ≈ n log₁₀ a_k`. -/
theorem eq5 (a : ℝ) (ha : 1 < a) :
    Tendsto (fun n : ℕ => Real.logb 10 (2 * (a ^ n - 1) / (a - 1)) - n * Real.logb 10 a) atTop
        (𝓝 (Real.logb 10 (2 / (a - 1)))) ∧
      Tendsto (fun n : ℕ => Real.logb 10 (2 * (a ^ n - 1) / (a - 1)) / (n * Real.logb 10 a))
        atTop (𝓝 1) := by
  have ha1 : 0 < a - 1 := by linarith
  have hlog : 0 < Real.logb 10 a := Real.logb_pos (by norm_num) ha
  have hdecomp : ∀ n : ℕ, 1 ≤ n →
      Real.logb 10 (2 * (a ^ n - 1) / (a - 1)) - n * Real.logb 10 a =
        Real.logb 10 (2 / (a - 1)) + Real.logb 10 (1 - (a ^ n)⁻¹) := by
    intro n hn
    have hp : 1 < a ^ n := one_lt_pow₀ ha (by omega)
    have hp0 : 0 < a ^ n := by linarith
    have h1 : 0 < 1 - (a ^ n)⁻¹ := by
      have : (a ^ n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
      linarith
    have e : 2 * (a ^ n - 1) / (a - 1) = (2 / (a - 1)) * a ^ n * (1 - (a ^ n)⁻¹) := by
      field_simp
      try ring
    rw [e, Real.logb_mul (mul_pos (div_pos two_pos ha1) hp0).ne' h1.ne',
      Real.logb_mul (div_pos two_pos ha1).ne' hp0.ne', Real.logb_pow]
    ring
  have hinv : Tendsto (fun n : ℕ => (a ^ n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt ha).inv_tendsto_atTop
  have h1 : Tendsto (fun n : ℕ => 1 - (a ^ n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hinv
  have hl : Tendsto (fun n : ℕ => Real.logb 10 (1 - (a ^ n)⁻¹)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_const (Real.log 10)
    simpa [Real.logb, Function.comp_def] using this
  have hA : Tendsto (fun n : ℕ => Real.logb 10 (2 * (a ^ n - 1) / (a - 1)) - n * Real.logb 10 a)
      atTop (𝓝 (Real.logb 10 (2 / (a - 1)))) := by
    have := (tendsto_const_nhds (x := Real.logb 10 (2 / (a - 1)))).add hl
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hdecomp n hn).symm
  refine ⟨hA, ?_⟩
  have hB : Tendsto (fun n : ℕ => (n:ℝ) * Real.logb 10 a) atTop atTop :=
    Tendsto.atTop_mul_const hlog tendsto_natCast_atTop_atTop
  have hC := hA.div_atTop hB
  have h3 := (tendsto_const_nhds (x := (1:ℝ))).add hC
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n:ℝ) * Real.logb 10 a ≠ 0 :=
    (mul_pos (by exact_mod_cast (show 0 < n by omega)) hlog).ne'
  rw [eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
  ring

/-- Eq. (6) set-up: for `N = kⁿ`, `a_kⁿ = N^{log_k a_k}`. -/
theorem pow_eq_rpow_logb (k a : ℝ) (hk : 1 < k) (ha : 0 < a) (n : ℕ) :
    (k ^ n) ^ Real.logb k a = a ^ n := by
  have hk0 : 0 < k := by linarith
  rw [← Real.rpow_natCast k n, ← Real.rpow_mul hk0.le, mul_comm, Real.rpow_mul hk0.le,
    Real.rpow_logb hk0 hk.ne' ha, Real.rpow_natCast]

/-- Eq. (6) sublinearity: the per-user overhead `N^{log_k a} (log_k N)^J / N` tends to `0` as
`N → ∞` iff `a < k`. -/
theorem eq6_sublinear (k a : ℝ) (hk : 1 < k) (ha : 0 < a) (J : ℕ) :
    Tendsto (fun N : ℝ => N ^ Real.logb k a * Real.logb k N ^ J / N) atTop (𝓝 0) ↔ a < k := by
  have hk0 : 0 < k := by linarith
  constructor
  · intro h
    by_contra hak
    push Not at hak
    have hc : 1 ≤ Real.logb k a := by
      rw [← Real.logb_self_eq_one hk]; exact Real.logb_le_logb_of_le hk hk0 hak
    have hev : ∀ᶠ N in atTop, 1 ≤ N ^ Real.logb k a * Real.logb k N ^ J / N := by
      filter_upwards [eventually_ge_atTop k] with N hN
      have hN1 : 1 ≤ N := by linarith
      have hN0 : 0 < N := by linarith
      have h1 : N ≤ N ^ Real.logb k a := by
        calc N = N ^ (1:ℝ) := (Real.rpow_one N).symm
          _ ≤ N ^ Real.logb k a := Real.rpow_le_rpow_of_exponent_le hN1 hc
      have h2 : 1 ≤ Real.logb k N := by
        rw [← Real.logb_self_eq_one hk]; exact Real.logb_le_logb_of_le hk hk0 hN
      have h3 : 1 ≤ Real.logb k N ^ J := one_le_pow₀ h2
      rw [le_div_iff₀ hN0, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h3 (le_trans hN0.le h1)]
    have hlt := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    obtain ⟨N, h1, h2⟩ := (hev.and hlt).exists
    linarith
  · intro h
    have hc : Real.logb k a < 1 := by
      rw [Real.logb_lt_iff_lt_rpow hk ha, Real.rpow_one]; exact h
    have hs : 0 < 1 - Real.logb k a := by linarith
    have hlo := (isLittleO_log_rpow_rpow_atTop (J:ℝ) hs).tendsto_div_nhds_zero
    have h2 := hlo.const_mul ((Real.log k ^ J)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hN0 : 0 < N := by linarith
    have hlk : 0 < Real.log k := Real.log_pos hk
    have hL : Real.logb k N = Real.log N / Real.log k := rfl
    have hpow : N ^ (1 - Real.logb k a) = N / N ^ Real.logb k a := by
      rw [Real.rpow_sub hN0, Real.rpow_one]
    have hq : 0 < N ^ Real.logb k a := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_natCast, hL, hpow, div_pow]
    field_simp
    try ring

/-- The k = 4 examples: square-lattice embedding `a₄ = 2` gives `N^{1/2}`; minimal surface
covering `a₄ = √2` gives `N^{1/4}`. -/
theorem k4_examples : Real.logb 4 2 = 1 / 2 ∧ Real.logb 4 (Real.sqrt 2) = 1 / 4 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  constructor
  · rw [Real.logb, h4]
    field_simp
  · rw [Real.logb, h4, Real.log_sqrt (by norm_num)]
    field_simp
    try ring

/-- Appendix C: `π a_k² < k π` gives `a_k < √k`, hence `log_k a_k < 1/2` (sub-square-root
overhead) for every `k > 1`. -/
theorem appC (k a : ℝ) (hk : 1 < k) (ha : 0 < a) (harea : Real.pi * a ^ 2 < k * Real.pi) :
    a < Real.sqrt k ∧ Real.logb k a < 1 / 2 := by
  have hk0 : 0 < k := by linarith
  have ha2 : a ^ 2 < k := by
    have := Real.pi_pos
    nlinarith
  have h1 : a < Real.sqrt k := (Real.lt_sqrt ha.le).2 ha2
  have hsq : Real.logb k (Real.sqrt k) = 1 / 2 := by
    have := (Real.log_pos hk).ne'
    rw [Real.logb, Real.log_sqrt hk0.le]
    field_simp
  refine ⟨h1, ?_⟩
  rw [← hsq]
  exact Real.logb_lt_logb hk ha h1

end Arxiv2306_09216.Scaling
