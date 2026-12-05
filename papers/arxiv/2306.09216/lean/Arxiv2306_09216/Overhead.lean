/-
arXiv 2306.09216 (Choi, Davis, Iñesta, Englund — Quantum Tree Networks), claim 14:
the sparse-node overhead N_v/N ≈ C_J · N^{log_k a_k} · (log_k N)^J (Eq. 6; J = 1 is the abstract's
O(N^{log_k a_k} · log_k N)), stated as a two-sided bound (Θ) for every n ≥ 1, with N = kⁿ.
Model (from Eqs. 2–4 of the paper): N_swap = 2(aⁿ − 1)/(a − 1) (Eq. 4), and the code level t is the
exact solution of ε₀ = N_swap 10^{−t} ε = ε, i.e. t = log₁₀ N_swap (Eq. 2 with ε₀ = ε);
overhead = C · N_swap · t^J for a code-dependent constant C ≥ 0 (J = 1 CSS, J = 2 surface code).

-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.Overhead

/-- Eq. 4: number of entanglement swaps in the sparse-node tree of depth n. -/
def nswap (a : ℝ) (n : ℕ) : ℝ := 2 * (a ^ n - 1) / (a - 1)

/-- Code level from ε₀ = N_swap 10^{−t} ε with ε₀ = ε. -/
def tlev (a : ℝ) (n : ℕ) : ℝ := Real.logb 10 (nswap a n)

/-- Per-node overhead model C · N_swap · t^J. -/
def ovh (C : ℝ) (J : ℕ) (a : ℝ) (n : ℕ) : ℝ := C * nswap a n * tlev a n ^ J

/-- `N^{log_k a} = aⁿ` and `log_k N = n` for N = kⁿ. -/
theorem N_forms (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ((k : ℝ) ^ n) ^ Real.logb k a = a ^ n ∧ Real.logb k ((k : ℝ) ^ n) = n := by
  have hk1 : (1:ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0:ℝ) < k := by linarith
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, mul_comm, Real.rpow_mul hk0.le,
      Real.rpow_logb hk0 hk1.ne' ha, Real.rpow_natCast]
  · rw [Real.logb_pow, Real.logb_self_eq_one hk1, mul_one]

/-- Claim 14 (upper bound, the O(·) statement): overhead ≤ C' · N^{log_k a} · (log_k N)^J. -/
theorem claim14_upper (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a) (C : ℝ) (hC : 0 ≤ C) (J : ℕ) :
    ∃ C' : ℝ, ∀ n : ℕ, 1 ≤ n →
      ovh C J a n ≤ C' * ((k : ℝ) ^ n) ^ Real.logb k a * Real.logb k ((k : ℝ) ^ n) ^ J := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 10 a + |Real.logb 10 (2 / (a - 1))| := ⟨_, rfl⟩
  refine ⟨C * (2 / (a - 1)) * L ^ J, fun n hn => ?_⟩
  obtain ⟨e1, e2⟩ := N_forms k hk a (by linarith) n
  rw [e1, e2]
  have ha1 : 0 < a - 1 := by linarith
  have hpow : a ≤ a ^ n := le_self_pow₀ ha.le (by omega)
  have hns_ge : 2 ≤ nswap a n := by
    unfold nswap; rw [le_div_iff₀ ha1]; nlinarith
  have hns_le : nswap a n ≤ 2 / (a - 1) * a ^ n := by
    unfold nswap
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha1]
    nlinarith [pow_pos (by linarith : (0:ℝ) < a) n]
  have ht0 : 0 ≤ tlev a n := Real.logb_nonneg (by norm_num) (by linarith)
  have ht_le : tlev a n ≤ n * L := by
    unfold tlev
    calc Real.logb 10 (nswap a n) ≤ Real.logb 10 (2 / (a - 1) * a ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hns_le
      _ = Real.logb 10 (2 / (a - 1)) + n * Real.logb 10 a := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      _ ≤ n * L := by
          have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
          have hla : 0 ≤ Real.logb 10 a := Real.logb_nonneg (by norm_num) ha.le
          have habs := le_abs_self (Real.logb 10 (2 / (a - 1)))
          have habs0 := abs_nonneg (Real.logb 10 (2 / (a - 1)))
          rw [hL]; nlinarith
  have htJ : tlev a n ^ J ≤ (n * L) ^ J := pow_le_pow_left₀ ht0 ht_le J
  unfold ovh
  calc C * nswap a n * tlev a n ^ J ≤ C * (2 / (a - 1) * a ^ n) * (n * L) ^ J := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hns_le hC) htJ (pow_nonneg ht0 J)
        exact mul_nonneg hC (by positivity)
    _ = C * (2 / (a - 1)) * L ^ J * a ^ n * (n : ℝ) ^ J := by rw [mul_pow]; ring

/-- Claim 14 (matching lower bound, so the scaling is exact up to constants). -/
theorem claim14_lower (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : 1 < a) (C : ℝ) (hC : 0 ≤ C) (J : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      C * c * ((k : ℝ) ^ n) ^ Real.logb k a * Real.logb k ((k : ℝ) ^ n) ^ J ≤ ovh C J a n := by
  have hla : 0 < Real.logb 10 a := Real.logb_pos (by norm_num) ha
  have hl2 : 0 < Real.logb 10 2 := Real.logb_pos (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (Real.logb 10 a) (Real.logb 10 2) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hla hl2
  have hma : m ≤ Real.logb 10 a := by rw [hm]; exact min_le_left _ _
  have hm2 : m ≤ Real.logb 10 2 := by rw [hm]; exact min_le_right _ _
  have ha0 : 0 < a := by linarith
  refine ⟨2 / a * m ^ J, by positivity, fun n hn => ?_⟩
  obtain ⟨e1, e2⟩ := N_forms k hk a ha0 n
  rw [e1, e2]
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have ha1 : 0 < a - 1 := by linarith
  have hp1 : 1 ≤ a ^ p := one_le_pow₀ ha.le
  have hns_lo : 2 * a ^ p ≤ nswap a (p + 1) := by
    unfold nswap; rw [le_div_iff₀ ha1, pow_succ]; nlinarith
  have ht_lo : ((p + 1 : ℕ) : ℝ) * m ≤ tlev a (p + 1) := by
    unfold tlev
    calc ((p + 1 : ℕ) : ℝ) * m ≤ Real.logb 10 2 + p * Real.logb 10 a := by
          push_cast
          have : (0:ℝ) ≤ p := by positivity
          nlinarith
      _ = Real.logb 10 (2 * a ^ p) := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      _ ≤ Real.logb 10 (nswap a (p + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hns_lo
  have htJ : (((p + 1 : ℕ) : ℝ) * m) ^ J ≤ tlev a (p + 1) ^ J :=
    pow_le_pow_left₀ (by positivity) ht_lo J
  unfold ovh
  calc C * (2 / a * m ^ J) * a ^ (p + 1) * (((p + 1 : ℕ) : ℝ)) ^ J
        = C * (2 * a ^ p) * (((p + 1 : ℕ) : ℝ) * m) ^ J := by
          rw [mul_pow, pow_succ]; field_simp
    _ ≤ C * nswap a (p + 1) * tlev a (p + 1) ^ J := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hns_lo hC) htJ (by positivity)
          exact mul_nonneg hC (by linarith)

end Arxiv2306_09216.Overhead
