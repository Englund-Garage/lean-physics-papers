/-
arXiv 2306.09216 (Quantum Tree Networks), claims 15–16: the dense-node overheads
N_CSS/N ≈ 38 log₁₀(2 log_k N)·log_k N and N_SC/N ≈ 8[log₁₀(2 log_k N)]²·log_k N, and the Eq. 7
constants C₁ = 38 log₁₀ a_k/(a_k − 1) (CSS) and C₂ = 8 [log₁₀ a_k]²/(a_k − 1) (surface code).
Model (paper text): overhead = (2 × number of layers) × n_phys/k_logic, with n_phys/k_logic = 19t
(good CSS code, saturating the paper's ≲ 19t) or (2t + 1)² (surface code); t = log₁₀ N_swap.
"≈" is formalized as: ratio → 1 (exact for dense CSS).
-/
import Mathlib
import Arxiv2306_09216.Overhead
import Arxiv2306_09216.Scaling

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Arxiv2306_09216.Constants

open Arxiv2306_09216.Overhead

/-- Claim 15 (dense, CSS): N_swap = 2 log_k N and n_phys/k_logic = 19t give exactly
`38 t log_k N`, t = log₁₀(2 log_k N). -/
theorem dense_css (L : ℝ) :
    2 * L * (19 * Real.logb 10 (2 * L)) = 38 * Real.logb 10 (2 * L) * L := by
  ring

/-- Claim 15 (dense, surface code): `2 log_k N (2t+1)² / (8 t² log_k N) → 1` as log_k N → ∞. -/
theorem dense_sc :
    Tendsto (fun L : ℝ => 2 * L * (2 * Real.logb 10 (2 * L) + 1) ^ 2
      / (8 * Real.logb 10 (2 * L) ^ 2 * L)) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℝ => Real.logb 10 (2 * L)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 10)).comp (tendsto_id.const_mul_atTop two_pos)
  have h1 : Tendsto (fun L : ℝ => (1 + (2 * Real.logb 10 (2 * L))⁻¹) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (ht.const_mul_atTop two_pos))).pow 2
  rw [show ((1:ℝ) + 0) ^ 2 = 1 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, eventually_gt_atTop 0] with L hL hL0
  field_simp
  ring

/-- Claim 16 (Eq. 7, J = 1): sparse CSS overhead / (C₁ N^{log_k a} log_k N) → 1,
C₁ = 38 log₁₀ a/(a − 1). -/
theorem sparse_css (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a) :
    Tendsto (fun n : ℕ => ovh 19 1 a n
      / (38 * Real.logb 10 a / (a - 1) * ((k : ℝ) ^ n) ^ Real.logb k a
          * Real.logb k ((k : ℝ) ^ n))) atTop (𝓝 1) := by
  have hlg : 0 < Real.logb 10 a := Real.logb_pos (by norm_num) ha
  have h5 := (Arxiv2306_09216.Scaling.eq5 a ha).2
  have hinv : Tendsto (fun n : ℕ => (a ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hinv |>.mul h5
  rw [show ((1:ℝ) - 0) * 1 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨e1, e2⟩ := N_forms k hk a (by linarith) n
  rw [e1, e2]
  unfold ovh tlev nswap
  generalize Real.logb 10 (2 * (a ^ n - 1) / (a - 1)) = T
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha1 : a - 1 ≠ 0 := by linarith
  have hapow : a ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hlg0 : Real.logb 10 a ≠ 0 := hlg.ne'
  field_simp
  ring

/-- Surface-code overhead model: N_swap · (2t + 1)². -/
def ovhSC (a : ℝ) (n : ℕ) : ℝ := nswap a n * (2 * tlev a n + 1) ^ 2

/-- Claim 16 (Eq. 7, J = 2): sparse surface-code overhead / (C₂ N^{log_k a} (log_k N)²) → 1,
C₂ = 8 [log₁₀ a]²/(a − 1). -/
theorem sparse_sc (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a) :
    Tendsto (fun n : ℕ => ovhSC a n
      / (8 * Real.logb 10 a ^ 2 / (a - 1) * ((k : ℝ) ^ n) ^ Real.logb k a
          * Real.logb k ((k : ℝ) ^ n) ^ 2)) atTop (𝓝 1) := by
  have hlg : 0 < Real.logb 10 a := Real.logb_pos (by norm_num) ha
  have h5 := (Arxiv2306_09216.Scaling.eq5 a ha).2
  have hinv : Tendsto (fun n : ℕ => (a ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt ha)
  have hinvn : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hq := h5.add (hinvn.const_mul (2 * Real.logb 10 a)⁻¹)
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hinv).mul (hq.pow 2)
  rw [show ((1:ℝ) - 0) * (1 + (2 * Real.logb 10 a)⁻¹ * 0) ^ 2 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨e1, e2⟩ := N_forms k hk a (by linarith) n
  rw [e1, e2]
  unfold ovhSC tlev nswap
  generalize Real.logb 10 (2 * (a ^ n - 1) / (a - 1)) = T
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha1 : a - 1 ≠ 0 := by linarith
  have hapow : a ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hlg0 : Real.logb 10 a ≠ 0 := hlg.ne'
  field_simp
  ring

end Arxiv2306_09216.Constants
