/-
Target `lee_router_stationary_second_moment`.
Source: Lee et al., npj Quantum Inf. 8, 75 (2022), arXiv:2005.01852v3, Supplementary Note 2, Eq. (2):
"E|Δ_t| ≤ sqrt(E Δ_t²) (Cauchy-Schwarz) = sqrt(m(1 − p_distant)/(2 − p_distant)) ≤ sqrt(m/2)."   (2)
The expectation is over the stationary distribution of the chain of Suppl. Eq. (1); m = 2n, p = p_distant.

Note: E[Δ_{t+1}² | Δ_t] = Δ_t²(1−p)² + (m − |Δ_t|) p (1−p), so stationarity gives the exact identity
(2 − p) E[Δ²] = (1 − p)(m − E|Δ|). The paper's "=" in Eq. (2) is therefore an upper bound (equality only
when E|Δ| = 0). This target states the exact identity and both inequalities of Eq. (2) the paper uses.
-/

import Arxiv2005_01852.LeeRouter.Basic

open Arxiv2005_01852.LeeRouter in
/-- Suppl. Note 2, Eq. (2) (corrected form): for any stationary distribution of the router backlog chain,
`(2 - p) E[Δ²] = (1 - p)(m - E|Δ|)`, hence `E[Δ²] ≤ m(1-p)/(2-p) ≤ m/2`, with `m = 2n`. -/
theorem lee_router_stationary_second_moment (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (π : ℤ → ℝ) (hπ : IsStationary n p π) :
    (2 - p) * sqMean n π = (1 - p) * (2 * (n : ℝ) - absMean n π) ∧
    sqMean n π ≤ 2 * (n : ℝ) * (1 - p) / (2 - p) ∧
    2 * (n : ℝ) * (1 - p) / (2 - p) ≤ 2 * (n : ℝ) / 2 := by
  refine ⟨stationary_identity n p hp0 π hπ, sqMean_le n p hp0 hp1 π hπ, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
