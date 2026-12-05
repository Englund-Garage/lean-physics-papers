/-
arXiv:2306.09216 ("Quantum Tree Networks"): Appendix C, k = 4 (claim 18).
Optimality half of a₄^{2D} = √2: no four unit disks cover a disk of radius R > √2.
Proof idea: on the boundary circle |z| = R each unit disk covers an arc of angular radius
β = arccos(√(R²−1)/R) < π/4, and four arcs of length < π/2 cannot cover the circle (Haar measure on AddCircle 2π).
-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.CoverOpt

open MeasureTheory

/-- The squared distance from (R cos t, R sin t) to (a, b), in polar form. -/
theorem dist_polar (R t a b : ℝ) :
    (R * Real.cos t - a) ^ 2 + (R * Real.sin t - b) ^ 2
      = R ^ 2 + (a ^ 2 + b ^ 2) - 2 * R * Real.sqrt (a ^ 2 + b ^ 2)
          * Real.cos (t - Complex.arg ⟨a, b⟩) := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hc := Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)
  have hs := Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)
  rw [hn] at hc hs
  simp only at hc hs
  rw [Real.cos_sub]
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq t + 2 * R * Real.cos t * hc + 2 * R * Real.sin t * hs

/-- A boundary point within unit distance of a centre sits at angle cos(t − φ) ≥ κ = √(R²−1)/R. -/
theorem cos_ge (R t a b : ℝ) (hR : 1 < R)
    (h : (R * Real.cos t - a) ^ 2 + (R * Real.sin t - b) ^ 2 ≤ 1) :
    Real.sqrt (R ^ 2 - 1) / R ≤ Real.cos (t - Complex.arg ⟨a, b⟩) := by
  rw [dist_polar] at h
  set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
  set c := Real.cos (t - Complex.arg ⟨a, b⟩)
  have hR0 : 0 < R := by linarith
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hq2 : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hq0 := Real.sqrt_nonneg (R ^ 2 - 1)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr0.eq_or_lt with h0 | hpos
  · rw [← h0] at hr2 h; nlinarith
  rw [div_le_iff₀ hR0]
  have key : r * Real.sqrt (R ^ 2 - 1) ≤ r * (c * R) := by
    nlinarith [sq_nonneg (r - Real.sqrt (R ^ 2 - 1))]
  exact le_of_mul_le_mul_left key hpos

/-- On the circle of circumference 2π: cos(t − φ) ≥ cos β with β ≥ 0 forces dist ≤ β. -/
theorem dist_le_of_cos (t φ β : ℝ) (hβ0 : 0 ≤ β)
    (h : Real.cos β ≤ Real.cos (t - φ)) :
    dist ((t : AddCircle (2 * Real.pi))) (φ : AddCircle (2 * Real.pi)) ≤ β := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  set s := t - φ - round ((2 * Real.pi)⁻¹ * (t - φ)) * (2 * Real.pi) with hs
  have hcs : Real.cos s = Real.cos (t - φ) := by
    rw [hs]; exact_mod_cast Real.cos_sub_int_mul_two_pi (t - φ) (round ((2 * Real.pi)⁻¹ * (t - φ)))
  have hle : |s| ≤ Real.pi := by
    have := AddCircle.norm_le_half_period (p := 2 * Real.pi) (x := ((t - φ : ℝ) : AddCircle (2 * Real.pi)))
      (by positivity)
    rw [AddCircle.norm_eq, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
    linarith
  by_contra hcon
  push Not at hcon
  have := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0 hle hcon
  rw [Real.cos_abs, hcs] at this
  linarith

/-- β = arccos(√(R²−1)/R) < π/4 when R > √2. -/
theorem beta_lt (R : ℝ) (hR : Real.sqrt 2 < R) :
    Real.arccos (Real.sqrt (R ^ 2 - 1) / R) < Real.pi / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hR0 : 0 < R := by linarith
  have hRR : 2 < R ^ 2 := by nlinarith
  have hq2 : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hq0 := Real.sqrt_nonneg (R ^ 2 - 1)
  have hlo : Real.sqrt 2 / 2 < Real.sqrt (R ^ 2 - 1) / R := by
    rw [lt_div_iff₀ hR0]
    nlinarith [sq_nonneg (Real.sqrt (R ^ 2 - 1) - Real.sqrt 2 / 2 * R)]
  have hhi : Real.sqrt (R ^ 2 - 1) / R ≤ 1 := by
    rw [div_le_one hR0]; nlinarith
  have := Real.arccos_lt_arccos (by nlinarith) hlo hhi
  rw [← Real.cos_pi_div_four, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at this
  exact this

/-- App C, k = 4, optimality: for R > √2, four unit disks never cover the radius-R disk. -/
theorem cover4_optimal (R : ℝ) (hR : Real.sqrt 2 < R) (a b : Fin 4 → ℝ) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 ≤ R ^ 2 ∧ ∀ j, 1 < (x - a j) ^ 2 + (y - b j) ^ 2 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hR1 : 1 < R := by
    have : (1:ℝ) < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hR0 : 0 < R := by linarith
  set κ := Real.sqrt (R ^ 2 - 1) / R with hκ
  set β := Real.arccos κ
  have hκ0 : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) hR0.le
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one hR0]
    have hq2 : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith [Real.sqrt_nonneg (R ^ 2 - 1)]
  have hcb : Real.cos β = κ := Real.cos_arccos (by linarith) hκ1
  have hb := beta_lt R hR
  have hb0 : 0 ≤ β := Real.arccos_nonneg _
  by_contra H
  push Not at H
  let φ : Fin 4 → AddCircle (2 * Real.pi) := fun j => ((Complex.arg ⟨a j, b j⟩ : ℝ) : AddCircle (2 * Real.pi))
  have hcov : (Set.univ : Set (AddCircle (2 * Real.pi))) ⊆ ⋃ j, Metric.closedBall (φ j) β := by
    intro x _
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨j, hj⟩ := H (R * Real.cos t) (R * Real.sin t) (by nlinarith [Real.sin_sq_add_cos_sq t])
    have hc : κ ≤ Real.cos (t - Complex.arg ⟨a j, b j⟩) := cos_ge R t (a j) (b j) hR1 hj
    rw [← hcb] at hc
    exact Set.mem_iUnion.2 ⟨j, Metric.mem_closedBall.2
      (dist_le_of_cos t _ β hb0 hc)⟩
  have hmeas : ENNReal.ofReal (2 * Real.pi) ≤ ENNReal.ofReal (8 * β) := by
    calc ENNReal.ofReal (2 * Real.pi) = volume (Set.univ : Set (AddCircle (2 * Real.pi))) :=
          (AddCircle.measure_univ (2 * Real.pi)).symm
      _ ≤ volume (⋃ j, Metric.closedBall (φ j) β) := measure_mono hcov
      _ ≤ ∑ j, volume (Metric.closedBall (φ j) β) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin 4, ENNReal.ofReal (2 * β) := Finset.sum_le_sum fun j _ => by
          rw [AddCircle.volume_closedBall]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (8 * β) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show 8 * β = 4 * (2 * β) by ring, ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmeas
  linarith

end Arxiv2306_09216.CoverOpt
