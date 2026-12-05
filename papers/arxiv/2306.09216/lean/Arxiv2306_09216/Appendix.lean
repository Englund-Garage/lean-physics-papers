/-
arXiv 2306.09216 (Quantum Tree Networks) — Appendix D (nested error correction, Eq. 8) and
Appendix E (router–router encoding: the sum bound behind N ≲ C'' N^{1+log_k a_k}(log_k N)^{J+1}/(J+1)).

-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.Appendix

/-- Logical error rate after `r` levels of nesting a `t`-error-correcting code:
`ε^{(r+1)} = ε_th (ε^{(r)}/ε_th)^{t+1}`, `ε^{(0)} = ε`. -/
def epsNested (εth ε : ℝ) (t : ℕ) : ℕ → ℝ
  | 0 => ε
  | r + 1 => εth * (epsNested εth ε t r / εth) ^ (t + 1)

/-- Appendix D, Eq. (8): `ε_L^{(r)} = ε_th (ε/ε_th)^{(t+1)^r}` (by induction on `r`). -/
theorem eqD8 (εth ε : ℝ) (hth : εth ≠ 0) (t r : ℕ) :
    epsNested εth ε t r = εth * (ε / εth) ^ ((t + 1) ^ r) := by
  induction r with
  | zero => simp [epsNested, div_mul_cancel₀ ε hth, mul_div_cancel₀ ε hth]
  | succ r ih =>
    rw [epsNested, ih, mul_div_cancel_left₀ _ hth, ← pow_mul, pow_succ]

/-- Appendix E: `Σ_{I<n} a^I I^J ≤ (Σ_{I<n} a^I)(Σ_{I<n} I^J)` (all terms nonnegative). -/
theorem appE_split (a : ℝ) (ha : 0 ≤ a) (J n : ℕ) :
    ∑ I ∈ Finset.range n, a ^ I * (I : ℝ) ^ J ≤
      (∑ I ∈ Finset.range n, a ^ I) * ∑ I ∈ Finset.range n, (I : ℝ) ^ J := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  have hnn : ∀ j ∈ Finset.range n, (0 : ℝ) ≤ a ^ i * (j : ℝ) ^ J :=
    fun j _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg (Nat.cast_nonneg j) _)
  exact Finset.single_le_sum (f := fun j : ℕ => a ^ i * (j : ℝ) ^ J) hnn hi

/-- Appendix E: geometric factor `Σ_{I<n} a^I = (aⁿ − 1)/(a − 1) ≤ aⁿ/(a − 1)` for `a > 1`. -/
theorem appE_geom (a : ℝ) (ha : 1 < a) (n : ℕ) :
    ∑ I ∈ Finset.range n, a ^ I ≤ a ^ n / (a - 1) := by
  rw [geom_sum_eq ha.ne' n]
  apply div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Appendix E: generalized harmonic number of order `−J`,
`H_{n−1}^{(−J)} = Σ_{I<n} I^J ≤ n^{J+1}/(J+1)` (integral comparison). -/
theorem appE_harm (J n : ℕ) :
    ∑ I ∈ Finset.range n, (I : ℝ) ^ J ≤ (n : ℝ) ^ (J + 1) / (J + 1) := by
  have hm : MonotoneOn (fun x : ℝ => x ^ J) (Set.Icc (0 : ℝ) (0 + n)) :=
    fun x hx y hy hxy => pow_le_pow_left₀ hx.1 hxy J
  have h := hm.sum_le_integral
  simp only [zero_add, integral_pow] at h
  simpa [zero_pow (Nat.succ_ne_zero J)] using h

/-- Appendix E, combined bound: `Σ_{I<n} (a^I I^J) ≤ aⁿ/(a − 1) · n^{J+1}/(J+1)`; with `N = kⁿ`,
`aⁿ = N^{log_k a}` (Scaling.pow_eq_rpow_logb) and `n = log_k N`, this is the paper's
`N_total < C'' N^{1+log_k a_k} (log_k N)^{J+1}/(J+1)` up to the constant `C' = C''(a−1)`. -/
theorem appE_bound (a : ℝ) (ha : 1 < a) (J n : ℕ) :
    ∑ I ∈ Finset.range n, a ^ I * (I : ℝ) ^ J ≤ a ^ n / (a - 1) * ((n : ℝ) ^ (J + 1) / (J + 1)) := by
  have h1 := appE_split a (by linarith) J n
  have h2 := appE_geom a ha n
  have h3 := appE_harm J n
  have h4 : 0 ≤ ∑ I ∈ Finset.range n, (I : ℝ) ^ J :=
    Finset.sum_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  have h5 : 0 ≤ a ^ n / (a - 1) := div_nonneg (by positivity) (by linarith)
  calc _ ≤ _ := h1
    _ ≤ a ^ n / (a - 1) * ∑ I ∈ Finset.range n, (I : ℝ) ^ J := mul_le_mul_of_nonneg_right h2 h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5

end Arxiv2306_09216.Appendix
