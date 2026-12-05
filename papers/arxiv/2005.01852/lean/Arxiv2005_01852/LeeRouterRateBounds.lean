/-
Target `lee_router_rate_bounds`.
Source: Lee et al., npj Quantum Inf. 8, 75 (2022), arXiv:2005.01852v3, Supplementary Note 2:
"the mean entanglement rate for a standard repeater is m p_distant / 2 t_distant."
"the mean entanglement rate for the described router architecture is hence (m − E|Δ_t|) p_distant / 2 t_distant,
where the expectation is taken over the stationary distribution of the Markov chain."
"Hence, the router rate is at least (1 − 1/sqrt(2m)) m p_distant / 2 t_distant."
Here m = 2n, p = p_distant, t = t_distant. The ergodic-theorem step (time average = stationary average)
is not formalized: the router rate is defined as the paper's stationary expression. The upper bound
(router rate ≤ m p / 2t, the standard-repeater rate) is the rate ceiling; it follows from E|Δ| ≥ 0.
-/

import Arxiv2005_01852.LeeRouter.Basic

open Finset

namespace Arxiv2005_01852.LeeRouter

/-- Standard (routerless) repeater mean rate `m p / (2 t)`, `m = 2n`. -/
noncomputable def standardRate (n : ℕ) (p t : ℝ) : ℝ := 2 * (n : ℝ) * p / (2 * t)

/-- Router mean rate `(m - E|Δ|) p / (2 t)` under the stationary distribution `π`, `m = 2n`. -/
noncomputable def routerRate (n : ℕ) (p t : ℝ) (π : ℤ → ℝ) : ℝ :=
  (2 * (n : ℝ) - absMean n π) * p / (2 * t)

end Arxiv2005_01852.LeeRouter

open Arxiv2005_01852.LeeRouter in
/-- Suppl. Note 2: `(1 - 1/√(2m)) · m p/(2t) ≤ (m - E|Δ|) p/(2t) ≤ m p/(2t)` with `m = 2n ≥ 2`. -/
theorem lee_router_rate_bounds (n : ℕ) (hn : 1 ≤ n) (p t : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 0 < t) (π : ℤ → ℝ) (hπ : IsStationary n p π) :
    (1 - 1 / Real.sqrt (2 * (2 * (n : ℝ)))) * standardRate n p t ≤ routerRate n p t π ∧
    routerRate n p t π ≤ standardRate n p t := by
  have hA := absMean_nonneg n p π hπ
  have hS := sqMean_le n p hp0 hp1 π hπ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- `E[Δ²] ≤ n`
  have hSn : sqMean n π ≤ n := by
    refine hS.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  -- Cauchy–Schwarz in the form `0 ≤ E[(|Δ| - E|Δ|)²] = E[Δ²] - (E|Δ|)²`.
  have hCS : absMean n π ^ 2 ≤ sqMean n π := by
    obtain ⟨hnn, hsum, -⟩ := hπ
    have h0 : 0 ≤ ∑ d ∈ states n, π d * (|(d : ℝ)| - absMean n π) ^ 2 :=
      sum_nonneg fun d hd => mul_nonneg (hnn d hd) (sq_nonneg _)
    have e : ∑ d ∈ states n, π d * (|(d : ℝ)| - absMean n π) ^ 2 =
        sqMean n π - 2 * absMean n π * absMean n π + absMean n π ^ 2 *
          ∑ d ∈ states n, π d := by
      have e' : ∀ d : ℤ, π d * (|(d : ℝ)| - absMean n π) ^ 2 =
          π d * (d : ℝ) ^ 2 - 2 * absMean n π * (π d * |(d : ℝ)|) + absMean n π ^ 2 * π d :=
        fun d => by rw [sub_sq, sq_abs]; ring
      rw [sum_congr rfl (fun d _ => e' d), sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      rfl
    rw [hsum] at e
    nlinarith
  -- Hence `E|Δ| ≤ √n`.
  set r := Real.sqrt (n : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hnR
  have hrr : r ^ 2 = n := Real.sq_sqrt hnR.le
  have hAr : absMean n π ≤ r := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_lt_mul'' hcon hcon hr0.le hr0.le]
  have h4n : Real.sqrt (2 * (2 * (n : ℝ))) = 2 * r := by
    rw [show 2 * (2 * (n : ℝ)) = (2 * r) ^ 2 by rw [mul_pow, hrr]; ring]
    exact Real.sqrt_sq (by linarith)
  have hpt : 0 ≤ p / (2 * t) := div_nonneg hp0.le (by linarith)
  unfold routerRate standardRate
  rw [h4n]
  constructor
  · have : (1 - 1 / (2 * r)) * (2 * (n : ℝ)) ≤ 2 * n - absMean n π := by
      rw [← hrr]; field_simp; nlinarith
    calc (1 - 1 / (2 * r)) * (2 * (n : ℝ) * p / (2 * t))
        = ((1 - 1 / (2 * r)) * (2 * (n : ℝ))) * (p / (2 * t)) := by ring
      _ ≤ (2 * n - absMean n π) * (p / (2 * t)) := mul_le_mul_of_nonneg_right this hpt
      _ = _ := by ring
  · calc (2 * (n : ℝ) - absMean n π) * p / (2 * t)
        = (2 * (n : ℝ) - absMean n π) * (p / (2 * t)) := by ring
      _ ≤ (2 * n) * (p / (2 * t)) := mul_le_mul_of_nonneg_right (by linarith) hpt
      _ = _ := by ring
