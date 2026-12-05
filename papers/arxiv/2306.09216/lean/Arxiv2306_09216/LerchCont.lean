/-
arXiv 2306.09216 (Quantum Tree Networks), claim 20 — analytic continuation (completes `Lerch.lean`).
Appendix E: Σ_{I=0}^{n−1} a^I I^J = Li_{−J}(a) − aⁿ Φ(a, −J, n), with Li and Φ "continued analytically
to z > 1". Here: explicit functions `LiC J`, `PhiC J n` on ℂ, analytic on ℂ ∖ {1}, equal to the defining
series on the open unit disk, unique with those properties (identity theorem), and the Appendix E identity
holds on all of ℂ ∖ {1} (in particular for real a_k > 1). J ≥ 1 throughout.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.LerchCont

open Metric

/-- Domain of the continuation. -/
def U : Set ℂ := {1}ᶜ

/-- Power-moment series Σ_{m ≥ 0} z^m m^k. -/
def S (k : ℕ) (z : ℂ) : ℂ := ∑' m : ℕ, z ^ m * (m : ℂ) ^ k

/-- Continuation of `S k`: G₀ = 1/(1−z), G_{k+1} = z G_k'. -/
def G : ℕ → ℂ → ℂ
  | 0 => fun z => (1 - z)⁻¹
  | k + 1 => fun z => z * deriv (G k) z

/-- Li_{−J} continued. -/
def LiC (J : ℕ) (z : ℂ) : ℂ := G J z

/-- Φ(z, −J, n) continued (binomial expansion of (m+n)^J). -/
def PhiC (J n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (J + 1), (J.choose k : ℂ) * (n : ℂ) ^ (J - k) * G k z

theorem U_isOpen : IsOpen U := isOpen_compl_singleton

theorem U_isPreconnected : IsPreconnected U := by
  have h : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank h 1).isPreconnected

theorem summable_S (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : Summable (fun m : ℕ => z ^ m * (m : ℂ) ^ k) := by
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℂ) k (r := z) hz
  simpa [mul_comm] using this

theorem G_analytic (k : ℕ) : AnalyticOnNhd ℂ (G k) U := by
  induction k with
  | zero =>
    intro z hz
    have h1 : (1 : ℂ) - z ≠ 0 := by
      intro h; apply hz; simp [sub_eq_zero.mp h |>.symm]
    exact (analyticAt_const.sub analyticAt_id).inv h1
  | succ k ih =>
    intro z hz
    exact analyticAt_id.mul (ih.deriv z hz)

theorem G_eq_S (k : ℕ) : ∀ z : ℂ, ‖z‖ < 1 → G k z = S k z := by
  induction k with
  | zero =>
    intro z hz
    simp only [G, S, pow_zero, mul_one]
    exact (tsum_geometric_of_norm_lt_one hz).symm
  | succ k ih =>
    intro z hz
    set r : ℝ := (‖z‖ + 1) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; positivity
    have hr1 : r < 1 := by rw [hr]; linarith
    have hzr : z ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, hr]; linarith
    have hev : G k =ᶠ[nhds z] S k := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) 1 by simpa using hz)] with y hy
      exact ih y (by simpa using hy)
    have hu : Summable (fun m : ℕ => (m : ℝ) ^ (k + 1) * r ^ m * r⁻¹) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k + 1) (r := r)
        (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)).mul_right _
    have hD : HasDerivAt (S k) (∑' m : ℕ, (m : ℂ) ^ (k + 1) * z ^ (m - 1)) z := by
      refine hasDerivAt_tsum_of_isPreconnected (g := fun (m : ℕ) (y : ℂ) => y ^ m * (m : ℂ) ^ k)
        (g' := fun (m : ℕ) (y : ℂ) => (m : ℂ) ^ (k + 1) * y ^ (m - 1))
        (u := fun m : ℕ => (m : ℝ) ^ (k + 1) * r ^ m * r⁻¹) hu isOpen_ball
        (convex_ball _ _).isPreconnected ?_ ?_ hzr (summable_S k z hz) hzr
      · intro m y _
        have := (hasDerivAt_pow m y).mul_const ((m : ℂ) ^ k)
        convert this using 1; ring
      · intro m y hy
        rw [mem_ball_zero_iff] at hy
        cases m with
        | zero => simp
        | succ j =>
          rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
          simp only [Nat.add_sub_cancel]
          have h1 : ‖y‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) hy.le _
          have h2 : r ^ (j + 1) * r⁻¹ = r ^ j := by
            rw [pow_succ, mul_assoc, mul_inv_cancel₀ hr0.ne', mul_one]
          rw [mul_assoc, h2]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    simp only [G]
    rw [hev.deriv_eq, hD.deriv, ← tsum_mul_left, S]
    congr 1; funext m
    rcases m with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- LiC agrees with the Li_{−J} series Σ_{m≥1} z^m m^J on the unit disk. -/
theorem LiC_series (J : ℕ) (hJ : 1 ≤ J) (z : ℂ) (hz : ‖z‖ < 1) :
    LiC J z = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ J := by
  rw [LiC, G_eq_S J z hz, S, (summable_S J z hz).tsum_eq_zero_add]
  have hJ0 : J ≠ 0 := by omega
  simp [hJ0]

/-- PhiC agrees with the Lerch series Σ_{m≥0} z^m (m+n)^J on the unit disk. -/
theorem PhiC_series (J n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    PhiC J n z = ∑' m : ℕ, z ^ m * ((m + n : ℕ) : ℂ) ^ J := by
  have hS : ∀ k ∈ Finset.range (J + 1), Summable (fun m : ℕ =>
      (J.choose k : ℂ) * (n : ℂ) ^ (J - k) * (z ^ m * (m : ℂ) ^ k)) :=
    fun k _ => (summable_S k z hz).mul_left _
  have hk : ∀ k ∈ Finset.range (J + 1), (J.choose k : ℂ) * (n : ℂ) ^ (J - k) * G k z =
      ∑' m : ℕ, (J.choose k : ℂ) * (n : ℂ) ^ (J - k) * (z ^ m * (m : ℂ) ^ k) := by
    intro k _; rw [G_eq_S k z hz, S, tsum_mul_left]
  rw [PhiC, Finset.sum_congr rfl hk, ← Summable.tsum_finsetSum hS]
  congr 1; funext m
  rw [Nat.cast_add, add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem LiC_analytic (J : ℕ) : AnalyticOnNhd ℂ (LiC J) U := by
  intro z hz
  exact G_analytic J z hz

theorem PhiC_analytic (J n : ℕ) : AnalyticOnNhd ℂ (PhiC J n) U := by
  intro z hz
  have : PhiC J n = ∑ k ∈ Finset.range (J + 1),
      fun z : ℂ => (J.choose k : ℂ) * (n : ℂ) ^ (J - k) * G k z := by
    ext; simp [PhiC]
  rw [this]
  exact Finset.analyticAt_sum _ fun k _ => analyticAt_const.mul (G_analytic k z hz)

/-- Uniqueness of the continuation of Li_{−J}. -/
theorem LiC_unique (J : ℕ) (hJ : 1 ≤ J) (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L U)
    (hser : ∀ z : ℂ, ‖z‖ < 1 → L z = ∑' m : ℕ, z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ J) :
    Set.EqOn L (LiC J) U := by
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  refine hL.eqOn_of_preconnected_of_eventuallyEq (LiC_analytic J) U_isPreconnected h0 ?_
  filter_upwards [isOpen_ball.mem_nhds (show (0:ℂ) ∈ ball (0:ℂ) 1 by simp)] with y hy
  have hy' : ‖y‖ < 1 := by simpa using hy
  rw [hser y hy', LiC_series J hJ y hy']

/-- Uniqueness of the continuation of Φ(·, −J, n). -/
theorem PhiC_unique (J n : ℕ) (P : ℂ → ℂ) (hP : AnalyticOnNhd ℂ P U)
    (hser : ∀ z : ℂ, ‖z‖ < 1 → P z = ∑' m : ℕ, z ^ m * ((m + n : ℕ) : ℂ) ^ J) :
    Set.EqOn P (PhiC J n) U := by
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  refine hP.eqOn_of_preconnected_of_eventuallyEq (PhiC_analytic J n) U_isPreconnected h0 ?_
  filter_upwards [isOpen_ball.mem_nhds (show (0:ℂ) ∈ ball (0:ℂ) 1 by simp)] with y hy
  have hy' : ‖y‖ < 1 := by simpa using hy
  rw [hser y hy', PhiC_series J n y hy']

/-- Appendix E identity on the whole continuation domain ℂ ∖ {1}. -/
theorem appE_lerch_continued (J : ℕ) (hJ : 1 ≤ J) (n : ℕ) (z : ℂ) (hz : z ∈ U) :
    ∑ I ∈ Finset.range n, z ^ I * (I : ℂ) ^ J = LiC J z - z ^ n * PhiC J n z := by
  have h0 : (0 : ℂ) ∈ U := by simp [U]
  have hf : AnalyticOnNhd ℂ (fun z : ℂ => ∑ I ∈ Finset.range n, z ^ I * (I : ℂ) ^ J) U := by
    intro w _
    have : (fun z : ℂ => ∑ I ∈ Finset.range n, z ^ I * (I : ℂ) ^ J) =
        ∑ I ∈ Finset.range n, fun z : ℂ => z ^ I * (I : ℂ) ^ J := by ext; simp
    rw [this]
    exact Finset.analyticAt_sum _ fun I _ => (analyticAt_id.pow I).mul analyticAt_const
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => LiC J z - z ^ n * PhiC J n z) U := by
    intro w hw
    exact (LiC_analytic J w hw).sub ((analyticAt_id.pow n).mul (PhiC_analytic J n w hw))
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg U_isPreconnected h0 ?_ hz
  filter_upwards [isOpen_ball.mem_nhds (show (0:ℂ) ∈ ball (0:ℂ) 1 by simp)] with y hy
  have hy' : ‖y‖ < 1 := by simpa using hy
  have hs := summable_S J y hy'
  have h1 := hs.sum_add_tsum_nat_add n
  have hLi : LiC J y = ∑' m : ℕ, y ^ m * (m : ℂ) ^ J := by rw [LiC, G_eq_S J y hy', S]
  have hPhi : y ^ n * PhiC J n y = ∑' m : ℕ, y ^ (m + n) * ((m + n : ℕ) : ℂ) ^ J := by
    rw [PhiC_series J n y hy', ← tsum_mul_left]
    congr 1; ext m; rw [pow_add]; ring
  show _ = _
  rw [hLi, hPhi, ← h1]
  push_cast
  ring

/-- The paper's case: real a_k > 1. -/
theorem appE_lerch_real_gt_one (J : ℕ) (hJ : 1 ≤ J) (n : ℕ) (a : ℝ) (ha : 1 < a) :
    ∑ I ∈ Finset.range n, (a : ℂ) ^ I * (I : ℂ) ^ J = LiC J a - (a : ℂ) ^ n * PhiC J n a := by
  refine appE_lerch_continued J hJ n a ?_
  simp only [U, Set.mem_compl_iff, Set.mem_singleton_iff]
  intro h
  have : a = 1 := by exact_mod_cast h
  linarith

end Arxiv2306_09216.LerchCont
