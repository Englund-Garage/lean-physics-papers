/-
Target `zalm_switch_tree_efficiency`.
Source: K. C. Chen, P. Dhara, M. Heuck, Y. Lee, W. Dai, S. Guha, D. Englund, "Zero-Added-Loss
Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks", Phys. Rev. Applied 19, 054029
(2023), doi:10.1103/PhysRevApplied.19.054029, arXiv:2206.03670v3 (equation numbers from arXiv v3).
Sec. III.A (motivation for zero-added-loss multiplexing): "the multiplexing requirements are very demanding
(~10^7 sources running in parallel) to achieve quasi-deterministic state generation. Considering 0.5 dB loss
per switch, ~10^7 would lead to 10^(−0.5/10 · log2(10^7)) ~ 7% efficiency."
Formalized: the stated expression lies in [6%, 8%] (its value is 6.88%).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-- Sec. III.A: a log2(10^7)-deep switch tree at 0.5 dB/switch transmits `10^(-0.05 log2 10^7) ∈ [0.06, 0.08]`. -/
theorem zalm_switch_tree_efficiency :
    (6 / 100 : ℝ) ≤ (10 : ℝ) ^ (-(5 / 10 / 10 : ℝ) * Real.logb 2 (10 ^ 7)) ∧
    (10 : ℝ) ^ (-(5 / 10 / 10 : ℝ) * Real.logb 2 (10 ^ 7)) ≤ 8 / 100 := by
  -- Reduce to `exp (-E)` with `E = (35/100) (log 10)^2 / log 2`.
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  -- log 10 = 3 log 2 + log (5/4), and 1/5 ≤ log (5/4) ≤ 1/4.
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h54u : Real.log (5 / 4) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num); linarith
  have h54l : 1 / 5 ≤ Real.log (5 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
    norm_num at this ⊢; linarith
  set L := Real.log 10 with hL
  set l := Real.log 2 with hl
  have hLl : 2.2794 ≤ L := by rw [h10]; linarith
  have hLu : L ≤ 2.3295 := by rw [h10]; linarith
  have hval : (10 : ℝ) ^ (-(5 / 10 / 10 : ℝ) * Real.logb 2 (10 ^ 7)) =
      Real.exp (-((35 / 100) * L ^ 2 / l)) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.logb, Real.log_pow]
    congr 1
    field_simp
    push_cast
    ring
  rw [hval]
  set E := (35 / 100) * L ^ 2 / l with hE
  have hEl : 2.62 ≤ E := by
    rw [hE, le_div_iff₀ hl2pos]; nlinarith
  have hEu : E ≤ 2.75 := by
    rw [hE, div_le_iff₀ hl2pos]; nlinarith
  have he1 := Real.exp_one_gt_d9
  have he1' := Real.exp_one_lt_d9
  -- lower bound on exp E
  have hexpl : 12.5 ≤ Real.exp E := by
    have h2 : Real.exp 2.62 = Real.exp 1 ^ 2 * Real.exp 0.62 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.62 by norm_num)
    have hmono : Real.exp 2.62 ≤ Real.exp E := Real.exp_le_exp.mpr hEl
    have : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by
      apply pow_le_pow_left₀ (by norm_num) he1.le
    nlinarith [Real.exp_pos 0.62]
  have hexpu : Real.exp E ≤ 16.5 := by
    have h3 : Real.exp 2.75 * Real.exp 0.25 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hq : (0.25 : ℝ) + 1 ≤ Real.exp 0.25 := Real.add_one_le_exp _
    have hmono : Real.exp E ≤ Real.exp 2.75 := Real.exp_le_exp.mpr hEu
    have : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (Real.exp_pos 1).le he1'.le
    nlinarith [Real.exp_pos 2.75]
  rw [Real.exp_neg]
  have hEpos : 0 < Real.exp E := Real.exp_pos E
  constructor
  · rw [le_inv_comm₀ (by norm_num) hEpos]; norm_num; linarith
  · rw [inv_le_comm₀ hEpos (by norm_num)]; norm_num; linarith
