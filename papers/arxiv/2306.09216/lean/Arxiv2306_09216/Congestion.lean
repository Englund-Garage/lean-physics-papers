/-
arXiv:2306.09216 ("Quantum Tree Networks"): Appendix A mesh-network congestion
(claim 17, partial). This covers the exact expectation identity behind the O(N_e²) fit. The per-pair crossing
probability p is a parameter here; its value for uniform segments in [0,1]² is not derived.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology

namespace Arxiv2306_09216.Congestion

/-- App A, linearity of expectation: with N_e random routing paths and a crossing event E s for each unordered pair s,
where every pair crosses with the same probability p (i.i.d. paths), the expected number of intersections is
C(N_e, 2)·p. -/
theorem expected_count {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (E : Finset (Fin N) → Set Ω) (hE : ∀ s, MeasurableSet (E s)) (p : ℝ)
    (hp : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 2, μ.real (E s) = p) :
    ∫ ω, ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 2, (E s).indicator 1 ω ∂μ
      = (N.choose 2 : ℝ) * p := by
  have hsum := integral_finset_sum (μ := μ) ((Finset.univ : Finset (Fin N)).powersetCard 2)
    (f := fun s => (E s).indicator (1 : Ω → ℝ))
    (fun s _ => ((integrable_const (1 : ℝ)).indicator (hE s) : Integrable ((E s).indicator (1 : Ω → ℝ)) μ))
  rw [hsum]
  rw [Finset.sum_congr rfl (fun s hs => by rw [integral_indicator_one (hE s), hp s hs])]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- App A, Fig. 4(d): the expected count is exactly quadratic, C(N_e,2)·p / N_e² → p/2. So the "0.115 N_e²" fit
corresponds to p ≈ 0.23. -/
theorem quadratic_scaling (p : ℝ) :
    Tendsto (fun N : ℕ => (N.choose 2 : ℝ) * p / (N : ℝ) ^ 2) atTop (𝓝 (p / 2)) := by
  have h : ∀ N : ℕ, 1 ≤ N → (N.choose 2 : ℝ) * p / (N : ℝ) ^ 2 = p / 2 * (1 - 1 / (N : ℝ)) := by
    intro N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Nat.cast_choose_two]
    field_simp
  have hl : Tendsto (fun N : ℕ => p / 2 * (1 - 1 / (N : ℝ))) atTop (𝓝 (p / 2)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_sub (1 : ℝ)
    simpa using this.const_mul (p / 2)
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (h N hN).symm

/-- Consistency check, not a derivation: the classical value p = 25/108 for two uniform random segments in a square
(quoted from the literature, not proved here) gives p/2 = 25/216 ≈ 0.1157, within 0.001 of the paper's fitted 0.115. -/
theorem fit_consistency : |(25 / 108 : ℝ) / 2 - 0.115| < 0.001 := by
  norm_num [abs_lt]

end Arxiv2306_09216.Congestion
