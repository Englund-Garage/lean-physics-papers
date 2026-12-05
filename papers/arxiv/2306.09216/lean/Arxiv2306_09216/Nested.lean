/-
arXiv 2306.09216 (Quantum Tree Networks), claim 19: Appendix D, nested error correction, Eqs. 9–14.
Model: r nesting levels, each correcting t errors; Eq. 8 ε_L^{(r)} = ε_th (ε/ε_th)^{(t+1)^r} (proved in
Appendix.lean); target ε₀ = N_swap ε_L^{(r)} with N_swap ≈ aⁿ (the paper's n log a_k).
Logs are natural logs.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

open Real Filter Topology

namespace Arxiv2306_09216.Nested

/-- Eq. 9 is exact given N_swap = aⁿ: aⁿ·ε_L^{(r)} = ε₀ iff
t = ((n log a + log(ε/ε₀))/log(ε_th/ε) + 1)^{1/r} − 1. -/
theorem eq9_exact (n r : ℕ) (hr : 1 ≤ r) (a ε ε0 εth t : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hε0 : 0 < ε0) (hth : ε < εth) (ht : 0 < t + 1)
    (hX : 0 < (n * log a + log (ε / ε0)) / log (εth / ε) + 1) :
    a ^ n * (εth * (ε / εth) ^ ((t + 1) ^ r)) = ε0 ↔
      t = ((n * log a + log (ε / ε0)) / log (εth / ε) + 1) ^ (1 / (r : ℝ)) - 1 := by
  have hεth : 0 < εth := by linarith
  have hl : 0 < log (εth / ε) := log_pos (by rw [one_lt_div hε]; exact hth)
  have hr0 : r ≠ 0 := by omega
  have e1 : (ε / εth) ^ ((t + 1) ^ r) = exp (-((t + 1) ^ r * log (εth / ε))) := by
    rw [rpow_def_of_pos (div_pos hε hεth)]
    congr 1
    rw [← inv_div, log_inv]; ring
  have e2 : a ^ n = exp (n * log a) := by rw [← log_pow, exp_log (pow_pos ha n)]
  have e3 : a ^ n * (εth * (ε / εth) ^ ((t + 1) ^ r))
      = exp (n * log a + log εth - (t + 1) ^ r * log (εth / ε)) := by
    rw [e1, e2, exp_sub, exp_add, exp_log hεth, exp_neg]; ring
  have hrel : log (ε / ε0) + log (εth / ε) = log εth - log ε0 := by
    rw [log_div hε.ne' hε0.ne', log_div hεth.ne' hε.ne']; ring
  have step1 : a ^ n * (εth * (ε / εth) ^ ((t + 1) ^ r)) = ε0 ↔
      (t + 1) ^ r = (n * log a + log (ε / ε0)) / log (εth / ε) + 1 := by
    rw [e3]
    constructor
    · intro h
      have h' : n * log a + log εth - (t + 1) ^ r * log (εth / ε) = log ε0 := by
        rw [← h, log_exp]
      field_simp
      linarith
    · intro h
      have h' : (t + 1) ^ r * log (εth / ε) = n * log a + log (ε / ε0) + log (εth / ε) := by
        rw [h]; field_simp
      rw [show n * log a + log εth - (t + 1) ^ r * log (εth / ε) = log ε0 by linarith,
        exp_log hε0]
  rw [step1]
  constructor
  · intro h
    rw [← h, one_div, pow_rpow_inv_natCast ht.le hr0]; ring
  · intro h
    have h1 : t + 1 = ((n * log a + log (ε / ε0)) / log (εth / ε) + 1) ^ (1 / (r : ℝ)) := by
      linarith
    rw [h1, one_div, rpow_inv_natCast_pow hX.le hr0]

/-- "Equation (9) recovers Eq. (5) for r = 1": with ε₀ = ε and ε_th = 10ε, t = n log₁₀ a. -/
theorem eq9_r1 (n : ℕ) (a ε : ℝ) (hε : 0 < ε) :
    ((n * log a + log (ε / ε)) / log (10 * ε / ε) + 1) ^ (1 / ((1 : ℕ) : ℝ)) - 1
      = n * logb 10 a := by
  have h1 : ε / ε = 1 := div_self hε.ne'
  have h2 : 10 * ε / ε = 10 := by field_simp
  rw [h1, h2, log_one]
  simp [logb]
  ring

/-- The code level of Eq. 9 with ε_th/ε = 10 (as in the main text), as a function of n. -/
def tlev (r : ℕ) (a ε ε0 : ℝ) (n : ℕ) : ℝ :=
  ((n * log a + log (ε / ε0)) / log 10 + 1) ^ (1 / (r : ℝ)) - 1

/-- Eq. 10: t ≈ (0.43 n log a)^{1/r}, i.e. t^r / (n log a / log 10) → 1 (1/log 10 = 0.434…). -/
theorem eq10 (r : ℕ) (hr : 1 ≤ r) (a ε ε0 : ℝ) (ha : 1 < a) :
    Tendsto (fun n : ℕ => tlev r a ε ε0 n ^ r / (n * log a / log 10)) atTop (𝓝 1) := by
  have hla : 0 < log a := log_pos ha
  have hl10 : 0 < log 10 := log_pos (by norm_num)
  have hr0 : r ≠ 0 := by omega
  have hrpos : (0:ℝ) < 1 / (r : ℝ) := by
    have : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = log (ε / ε0) / log 10 + 1 := ⟨_, rfl⟩
  have hY : Tendsto (fun n : ℕ => (n : ℝ) * log a / log 10) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hla).atTop_div_const hl10
  have hXeq : ∀ n : ℕ, (n * log a + log (ε / ε0)) / log 10 + 1 = n * log a / log 10 + K := by
    intro n; rw [hK]; ring
  have hXY : Tendsto (fun n : ℕ => (n * log a / log 10 + K) / (n * log a / log 10)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := K)).mul (tendsto_inv_atTop_zero.comp hY))
    rw [show (1:ℝ) + K * 0 = 1 by ring] at h
    refine h.congr' ?_
    filter_upwards [hY.eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      rintro h0; simp [h0] at hn
    simp only [Function.comp]
    field_simp
    try ring
  have hu := ((hXY.rpow_const (p := 1 / (r : ℝ)) (Or.inl one_ne_zero)).sub
    ((tendsto_rpow_neg_atTop hrpos).comp hY)).pow r
  rw [show ((1:ℝ) ^ (1 / (r : ℝ)) - 0) ^ r = 1 by simp] at hu
  refine hu.congr' ?_
  filter_upwards [hY.eventually_gt_atTop 0, hY.eventually_gt_atTop (-K)] with n hYn hXn
  have hXn' : 0 < n * log a / log 10 + K := by linarith
  simp only [Function.comp]
  unfold tlev
  rw [hXeq n]
  have hYr : ((n * log a / log 10) ^ (1 / (r : ℝ))) ^ r = n * log a / log 10 := by
    rw [one_div, rpow_inv_natCast_pow hYn.le hr0]
  have hYpos : 0 < (n * log a / log 10) ^ (1 / (r : ℝ)) := rpow_pos_of_pos hYn _
  rw [div_rpow hXn'.le hYn.le, rpow_neg hYn.le]
  rw [show (n * log a / log 10 + K) ^ (1 / (r : ℝ)) / (n * log a / log 10) ^ (1 / (r : ℝ))
      - ((n * log a / log 10) ^ (1 / (r : ℝ)))⁻¹
      = ((n * log a / log 10 + K) ^ (1 / (r : ℝ)) - 1) / (n * log a / log 10) ^ (1 / (r : ℝ)) by
    field_simp]
  rw [div_pow, hYr]

/-- Eqs. 11–12: N_tot/N = 2 (19 t)^r (aⁿ − 1)/(a − 1) (Gilbert–Varshamov rate 19t at each level) is
asymptotically (2/log 10)·(log a/(a − 1))·19^r·N^{log_k a}·log_k N; 2/log 10 = 0.868… (printed 0.86). -/
theorem eq12 (r : ℕ) (hr : 1 ≤ r) (a ε ε0 : ℝ) (ha : 1 < a) :
    Tendsto (fun n : ℕ => 2 * (19 * tlev r a ε ε0 n) ^ r * ((a ^ n - 1) / (a - 1))
      / (2 / log 10 * (log a / (a - 1)) * 19 ^ r * a ^ n * n)) atTop (𝓝 1) := by
  have h10 := eq10 r hr a ε ε0 ha
  have hinv : Tendsto (fun n : ℕ => (a ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
  have h := h10.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hinv)
  rw [show (1:ℝ) * (1 - 0) = 1 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hla : 0 < log a := log_pos ha
  have hl10 : 0 < log 10 := log_pos (by norm_num)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha1 : a - 1 ≠ 0 := by linarith
  have hapow : a ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  generalize tlev r a ε ε0 n = T
  rw [mul_pow]
  field_simp

/-- Eq. 13 as derived: (t+1)^r = X ⇔ r = log X / log(t+1). -/
theorem eq13_exact (r : ℕ) (t X : ℝ) (ht : 0 < t) (hX : 0 < X) :
    (t + 1) ^ r = X ↔ (r : ℝ) = log X / log (t + 1) := by
  have hl : 0 < log (t + 1) := log_pos (by linarith)
  constructor
  · intro h
    rw [← h, log_pow]; field_simp
  · intro h
    have h' : log ((t + 1) ^ r) = log X := by
      rw [log_pow, h]; field_simp
    exact log_injOn_pos (Set.mem_Ioi.2 (pow_pos (by linarith) r)) (Set.mem_Ioi.2 hX) h'

/-- Eq. 13 as printed (r ≈ log X / (t+1)) is not the solution of (t+1)^r = X: t = 1, r = 3, X = 8. -/
theorem eq13_as_printed_ne :
    ((1 : ℝ) + 1) ^ 3 = 8 ∧ ((3 : ℕ) : ℝ) ≠ log 8 / ((1 : ℝ) + 1) := by
  refine ⟨by norm_num, ?_⟩
  intro h
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have h' : log 8 = 6 := by
    push_cast at h
    field_simp at h
    linarith
  linarith [Real.log_two_lt_d9]

/-- Eq. 14 from Eq. 13: with r = log X/log(t+1), 19^r = X^{log 19 / log(t+1)}. -/
theorem eq14_from_eq13 (t X : ℝ) (hX : 0 < X) :
    (19 : ℝ) ^ (log X / log (t + 1)) = X ^ (log 19 / log (t + 1)) := by
  rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos hX]
  congr 1
  ring

/-- The exponent log 19/log(t+1) equals log 19 (= 2.94, as printed) for no integer t ≥ 1. -/
theorem eq14_exponent_ne (t : ℕ) (ht : 1 ≤ t) : log 19 / log ((t : ℝ) + 1) ≠ log 19 := by
  intro h
  have hl19 : 0 < log 19 := log_pos (by norm_num)
  by_cases hL : log ((t : ℝ) + 1) = 0
  · rw [hL, div_zero] at h; linarith
  · have hL1 : log ((t : ℝ) + 1) = 1 := by
      field_simp at h
      nlinarith
    rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | h2
    · norm_num at hL1
      linarith [Real.log_two_lt_d9]
    · have h2' : (2:ℝ) ≤ t := by exact_mod_cast h2
      have hle : log 3 ≤ log ((t : ℝ) + 1) := log_le_log (by norm_num) (by linarith)
      have h3 : 1 < log 3 := by
        rw [lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
      linarith

end Arxiv2306_09216.Nested
