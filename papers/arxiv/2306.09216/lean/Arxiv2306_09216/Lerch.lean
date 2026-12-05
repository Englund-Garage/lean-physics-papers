/-
arXiv 2306.09216 (Quantum Tree Networks), claim 20: the Appendix E identity
Σ_{I=0}^{n−1} a^I I^J = Li_{−J}(a) − aⁿ Φ(a, −J, n), stated with the series definitions of Li and Φ.
It is proved on their domain of convergence |a| < 1 (J ≥ 1). The paper uses the analytic continuation
to a > 1, which is NOT formalized here, so claim 20 is PARTIAL.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.Lerch

/-- Polylogarithm of order −J: Li_{−J}(z) = Σ_{m ≥ 1} z^m m^J. -/
def Li (J : ℕ) (z : ℝ) : ℝ := ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ J

/-- Lerch transcendent Φ(z, −J, v) = Σ_{m ≥ 0} z^m (m + v)^J. -/
def Phi (z : ℝ) (J : ℕ) (v : ℕ) : ℝ := ∑' m : ℕ, z ^ m * ((m + v : ℕ) : ℝ) ^ J

/-- Appendix E identity on |a| < 1, J ≥ 1. -/
theorem appE_lerch (J : ℕ) (hJ : 1 ≤ J) (a : ℝ) (ha : |a| < 1) (n : ℕ) :
    ∑ I ∈ Finset.range n, a ^ I * (I : ℝ) ^ J = Li J a - a ^ n * Phi a J n := by
  have hs : Summable (fun m : ℕ => a ^ m * (m : ℝ) ^ J) := by
    have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) J (r := a) (by simpa using ha)
    simpa [mul_comm] using this
  have h1 := hs.sum_add_tsum_nat_add n
  have h0 := hs.tsum_eq_zero_add
  have hJ0 : J ≠ 0 := by omega
  have hLi : Li J a = ∑' m : ℕ, a ^ m * (m : ℝ) ^ J := by
    rw [h0]; simp [Li, zero_pow hJ0]
  have hPhi : a ^ n * Phi a J n = ∑' m : ℕ, a ^ (m + n) * ((m + n : ℕ) : ℝ) ^ J := by
    rw [Phi, ← tsum_mul_left]
    congr 1; ext m; rw [pow_add]; ring
  rw [hLi, hPhi, ← h1]
  push_cast
  ring

end Arxiv2306_09216.Lerch
