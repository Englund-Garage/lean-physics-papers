/- Copyright (c) 2026 Dirk Englund and contributors. Apache-2.0.
arXiv:2306.09216 ("Scalable Quantum Networks: Congestion-Free Hierarchical Entanglement Routing
with Error Correction", Choi, Davis, Iñesta, Englund) — Closing the remaining 2 partial
mathematical claims in `formalization.yaml`:

  * Claim 17 (`Congestion`): Derive from first principles the exact probability `p = 25 / 108`
    that two independent uniform random line segments in the unit square `[0, 1]^2` intersect,
    via Sylvester's four-point identity `p = (1/3)(1 - 4 E[Area(△ABC)])` and the elementary
    iterated-polynomial evaluation `E[Area(△ABC)] = 11 / 144`, then instantiate
    `Arxiv2306_09216.Congestion.expected_count` and `quadratic_scaling` to obtain `25 / 216`.
  * Claim 18 (`Covering`): Prove the universal boundary-arc upper bound `R ≤ 1 / sin(π / k)` for
    any `k ≥ 3` unit disks covering a disk of radius `R` (via an elementary zero-measure finite
    pigeonhole argument on `M` equally spaced boundary points!), yielding:
      - global optimality `a₄^{2D} = √2` over ALL 4-unit-disk configurations (`IsGreatest`),
      - exact 3-disk optimal radius `a₃^{2D} = 2 / √3` (both achievability and optimality), and
      - 7-disk achievability `2 ≤ a₇^{2D}` (center disk + 6-disk ring).

Candidate formalization (41 theorems, standard Lean axioms `{propext, Classical.choice, Quot.sound}`
only, complete proofs): proof bodies were synthesized by Ergo (`amazon-fmr/ergo`) and kernel-checked
on Lean v4.36.0 (`lean-physics-papers` `f7358021`). Submitted for independent statement-fidelity and
faithfulness review. -/
import Arxiv2306_09216.Congestion
import Arxiv2306_09216.Covering
import Mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators Classical

namespace Arxiv2306_09216.Claims17_18

/-! ## Part 1 (Claim 17): Exact Segment-Crossing Probability `p = 25 / 108` in `[0, 1]^2` -/

/-- The unit square `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
def unitSq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- The uniform probability measure on the unit square `[0, 1]^2` (Lebesgue measure restricted
to `unitSq`). -/
def unitSqMeasure : Measure (ℝ × ℝ) := volume.restrict unitSq

/-- Product measure for 3 independent uniform points in `[0, 1]^2`. -/
def unitSqMeasure3 : Measure ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure)

/-- Product measure for 4 independent uniform points in `[0, 1]^2`. -/
def unitSqMeasure4 : Measure ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  unitSqMeasure.prod unitSqMeasure3

/-- Signed twice-area (2D cross product / orientation determinant) of the triple `(a, b, c)`:
`orient a b c = (b.1 - a.1)(c.2 - a.2) - (b.2 - a.2)(c.1 - a.1)`. -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Euclidean area of triangle `△ a b c`: `|orient a b c| / 2`. -/
def triArea (a b c : ℝ × ℝ) : ℝ := |orient a b c| / 2

/-- Four points are in general position if no three are collinear. -/
def GeneralPosition (a b c d : ℝ × ℝ) : Prop :=
  orient a b c ≠ 0 ∧ orient a b d ≠ 0 ∧ orient a c d ≠ 0 ∧ orient b c d ≠ 0

/-- Orientation criterion for strict crossing of open line segments `ab` and `cd`. -/
def SegsCross (a b c d : ℝ × ℝ) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

/-- Parametric open-segment intersection of `ab` and `cd`. -/
def SegsIntersectOpen (a b c d : ℝ × ℝ) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
    (1 - t) * a.1 + t * b.1 = (1 - s) * c.1 + s * d.1 ∧
    (1 - t) * a.2 + t * b.2 = (1 - s) * c.2 + s * d.2

/-- Orientation criterion for `d` lying strictly in the interior of triangle `△ a b c`. -/
def InOpenTriangle (d a b c : ℝ × ℝ) : Prop :=
  0 < orient a b d * orient a b c ∧
  0 < orient b c d * orient b c a ∧
  0 < orient c a d * orient c a b

/-- `k` unit disks centered at `c : Fin k → ℝ × ℝ` cover the closed disk of radius `R` around `0`. -/
def CoversDisk (k : ℕ) (R : ℝ) (c : Fin k → ℝ × ℝ) : Prop :=
  ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ R ^ 2 → ∃ i : Fin k, (x - (c i).1) ^ 2 + (y - (c i).2) ^ 2 ≤ 1

/-! ### Layer 1A: Elementary 1D Polynomial Integrals → `E[Area(△ABC)] = 11 / 144` -/

theorem isProbabilityMeasure_unitSqMeasure : IsProbabilityMeasure unitSqMeasure := by
  constructor
  rw [unitSqMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [unitSq, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc]
  norm_num

theorem integral_abs_sub_Icc {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, |m - y| = m ^ 2 - m + 1 / 2 := by
  have hm0 : 0 ≤ m := hm.1
  have hm1 : m ≤ 1 := hm.2
  have hcont : Continuous (fun y : ℝ => |m - y|) := by fun_prop
  have hsplit :
      (∫ y in (0 : ℝ)..m, |m - y|) + (∫ y in m..1, |m - y|) =
        ∫ y in (0 : ℝ)..1, |m - y| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h₁ : ∫ y in (0 : ℝ)..m, |m - y| = m ^ 2 / 2 := by
    calc
      (∫ y in (0 : ℝ)..m, |m - y|) = ∫ y in (0 : ℝ)..m, (m - y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hm0] at hy
        change |m - y| = m - y
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      _ = m ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const,
          integral_id]
        simp
        ring
  have h₂ : ∫ y in m..1, |m - y| = (1 - m) ^ 2 / 2 := by
    calc
      (∫ y in m..1, |m - y|) = ∫ y in m..1, (y - m) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hm1] at hy
        change |m - y| = y - m
        rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]
        ring
      _ = (1 - m) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
        simp
        ring
  rw [← hsplit, h₁, h₂]
  ring

theorem integral_y_slice {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        |((1 - t) * y₁ + t * y₃) - y₂| =
      1 / 3 - t * (1 - t) / 6 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hderiv (A B C x : ℝ) :
      HasDerivAt (fun y : ℝ => A * y + B / 2 * y ^ 2 + C / 3 * y ^ 3)
        (A + B * x + C * x ^ 2) x := by
    have h₁ := (hasDerivAt_id x).const_mul A
    have h₂ := (hasDerivAt_pow 2 x).const_mul (B / 2)
    have h₃ := (hasDerivAt_pow 3 x).const_mul (C / 3)
    convert h₁.add (h₂.add h₃) using 1
    · funext y
      dsimp
      ring
    · norm_num
      ring
  have h_poly (A B C : ℝ) :
      (∫ y in (0 : ℝ)..1, (A + B * y + C * y ^ 2)) = A + B / 2 + C / 3 := by
    have hcont : ContinuousOn
        (fun y : ℝ => A * y + B / 2 * y ^ 2 + C / 3 * y ^ 3) (Set.Icc 0 1) := by
      fun_prop
    have hderiv' : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => A * y + B / 2 * y ^ 2 + C / 3 * y ^ 3)
          (A + B * x + C * x ^ 2) x := by
      intro x _
      exact hderiv A B C x
    have hint : IntervalIntegrable (fun x : ℝ => A + B * x + C * x ^ 2) volume 0 1 :=
      (by fun_prop : Continuous (fun x : ℝ => A + B * x + C * x ^ 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) hcont hderiv' hint]
    norm_num
  have h₁ : ∀ y₁ ∈ Set.uIcc (0 : ℝ) 1, ∀ y₃ ∈ Set.uIcc (0 : ℝ) 1,
      (∫ y₂ in (0 : ℝ)..1, |((1 - t) * y₁ + t * y₃) - y₂|) =
        ((1 - t) * y₁ + t * y₃) ^ 2 - ((1 - t) * y₁ + t * y₃) + 1 / 2 := by
    intro y₁ hy₁ y₃ hy₃
    rw [Set.uIcc_of_le zero_le_one] at hy₁ hy₃
    apply integral_abs_sub_Icc
    have h₁t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    constructor
    · exact add_nonneg (mul_nonneg h₁t hy₁.1) (mul_nonneg ht0 hy₃.1)
    · have hle : (1 - t) * y₁ + t * y₃ ≤ (1 - t) * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁.2 h₁t)
          (mul_le_mul_of_nonneg_left hy₃.2 ht0)
      nlinarith
  calc
    _ = ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1,
          (((1 - t) * y₁ + t * y₃) ^ 2 - ((1 - t) * y₁ + t * y₃) + 1 / 2) := by
      apply intervalIntegral.integral_congr
      intro y₁ hy₁
      apply intervalIntegral.integral_congr
      intro y₃ hy₃
      exact h₁ y₁ hy₁ y₃ hy₃
    _ = ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1,
          ((((1 - t) * y₁) ^ 2 - (1 - t) * y₁ + 1 / 2) +
            (2 * ((1 - t) * y₁) * t - t) * y₃ + t ^ 2 * y₃ ^ 2) := by
      apply intervalIntegral.integral_congr
      intro y₁ _
      apply intervalIntegral.integral_congr
      intro y₃ _
      ring
    _ = ∫ y₁ in (0 : ℝ)..1,
          ((((1 - t) * y₁) ^ 2 - (1 - t) * y₁ + 1 / 2) +
            (2 * ((1 - t) * y₁) * t - t) / 2 + t ^ 2 / 3) := by
      apply intervalIntegral.integral_congr
      intro y₁ _
      exact h_poly _ _ _
    _ = ∫ y₁ in (0 : ℝ)..1,
          ((t ^ 2 / 3 - t / 2 + 1 / 2) + ((1 - t) * t - (1 - t)) * y₁ +
            (1 - t) ^ 2 * y₁ ^ 2) := by
      apply intervalIntegral.integral_congr
      intro y₁ _
      ring
    _ = _ := by
      rw [h_poly]
      ring

theorem integral_x_ordered :
    ∫ x₁ in (0 : ℝ)..1, ∫ x₃ in x₁..1, ∫ x₂ in x₁..x₃,
        ((x₃ - x₁) / 6 - (x₂ - x₁) * (x₃ - x₂) / (12 * (x₃ - x₁))) =
      11 / 864 := by
  have h_inner (a b : ℝ) :
      (∫ x in a..b, ((b - a) / 6 - (x - a) * (b - x) / (12 * (b - a)))) =
        11 / 72 * (b - a) ^ 2 := by
    by_cases hab : b = a
    · subst b
      simp
    · have hba : b - a ≠ 0 := sub_ne_zero.mpr hab
      let f : ℝ → ℝ := fun x =>
        (b - a) / 6 * x - (x - a) ^ 2 / 24 + (x - a) ^ 3 / (36 * (b - a))
      have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt f
          ((b - a) / 6 - (x - a) * (b - x) / (12 * (b - a))) x := by
        intro x _
        have h0 := (((hasDerivAt_const x ((b - a) / 6)).mul (hasDerivAt_id x)).sub
          (((hasDerivAt_id x).sub_const a).pow 2 |>.div_const 24)).add
          (((hasDerivAt_id x).sub_const a).pow 3 |>.div_const (36 * (b - a)))
        have h1 : HasDerivAt f _ x := h0.congr_of_eventuallyEq
          (Filter.Eventually.of_forall (fun y => rfl))
        apply h1.congr_deriv
        simp only [id_eq]
        field_simp [hba]
        ring
      have hint : IntervalIntegrable
          (fun x : ℝ => (b - a) / 6 - (x - a) * (b - x) / (12 * (b - a)))
          volume a b := by
        apply Continuous.intervalIntegrable
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      dsimp [f]
      field_simp [hba]
      ring
  simp_rw [h_inner]
  have h_middle (a : ℝ) :
      (∫ x in a..1, 11 / 72 * (x - a) ^ 2) = 11 / 216 * (1 - a) ^ 3 := by
    let f : ℝ → ℝ := fun x => 11 / 216 * (x - a) ^ 3
    have hderiv : ∀ x ∈ Set.uIcc a 1, HasDerivAt f (11 / 72 * (x - a) ^ 2) x := by
      intro x _
      have h0 := (hasDerivAt_const x (11 / 216 : ℝ)).mul
        (((hasDerivAt_id x).sub_const a).pow 3)
      have h1 : HasDerivAt f _ x := h0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun y => rfl))
      apply h1.congr_deriv
      simp only [id_eq]
      ring
    have hint : IntervalIntegrable (fun x : ℝ => 11 / 72 * (x - a) ^ 2) volume a 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [f]
    ring
  simp_rw [h_middle]
  let f : ℝ → ℝ := fun x => -11 / 864 * (1 - x) ^ 4
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt f (11 / 216 * (1 - x) ^ 3) x := by
    intro x _
    have h0 := (hasDerivAt_const x (-11 / 864 : ℝ)).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 4)
    have h1 : HasDerivAt f _ x := h0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => rfl))
    apply h1.congr_deriv
    simp only [Pi.sub_apply, id_eq]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 11 / 216 * (1 - x) ^ 3) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [f]
  norm_num

theorem triArea_eq_mul_abs_sub {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (hx : x₁ < x₃) :
    triArea (x₁, y₁) (x₂, y₂) (x₃, y₃) =
      ((x₃ - x₁) / 2) *
        |((1 - (x₂ - x₁) / (x₃ - x₁)) * y₁ + ((x₂ - x₁) / (x₃ - x₁)) * y₃) - y₂| := by
  have hd : 0 < x₃ - x₁ := sub_pos.mpr hx
  have h : orient (x₁, y₁) (x₂, y₂) (x₃, y₃) =
      (x₃ - x₁) *
        (((1 - (x₂ - x₁) / (x₃ - x₁)) * y₁ + ((x₂ - x₁) / (x₃ - x₁)) * y₃) - y₂) := by
    simp only [orient]
    field_simp
    <;> ring
  rw [triArea, h, abs_mul, abs_of_pos hd]
  <;> ring

theorem integral_triArea_y_fixed_x {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
        triArea (x₁, y₁) (x₂, y₂) (x₃, y₃) =
      (x₃ - x₁) / 6 - (x₂ - x₁) * (x₃ - x₂) / (12 * (x₃ - x₁)) := by
  have h13 : x₁ < x₃ := lt_trans h12 h23
  have hx : x₃ - x₁ ≠ 0 := ne_of_gt (sub_pos.mpr h13)
  have ht : (x₂ - x₁) / (x₃ - x₁) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr h12.le) (sub_nonneg.mpr h13.le)
    · exact (div_le_one (sub_pos.mpr h13)).mpr (sub_le_sub_right h23.le x₁)
  simp_rw [triArea_eq_mul_abs_sub h13]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_y_slice ht]
  field_simp
  <;> ring

theorem measurePreserving_splitXY_unitSq3 :
    MeasurePreserving
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2)))
      unitSqMeasure3
      (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))).prod
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ : unitSqMeasure = μ.prod μ := by
    have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
      Measure.volume_eq_prod ℝ ℝ
    change (volume : Measure (ℝ × ℝ)).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = _
    rw [hvol, Measure.prod_restrict]
  let swap4 {α β γ δ : Type} (p : (α × β) × (γ × δ)) : (α × γ) × (β × δ) :=
    ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap4 {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
      [MeasurableSpace γ] [MeasurableSpace δ]
      (μ : Measure α) (ν : Measure β) (ρ : Measure γ) (τ : Measure δ)
      [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
      MeasurePreserving swap4 ((μ.prod ν).prod (ρ.prod τ))
        ((μ.prod ρ).prod (ν.prod τ)) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : ((α × β) × (γ × δ)) ≃ᵐ (α × β × (γ × δ)))
        ((μ.prod ν).prod (ρ.prod τ)) (μ.prod (ν.prod (ρ.prod τ))) :=
      measurePreserving_prodAssoc μ ν (ρ.prod τ)
    have h2 : MeasurePreserving
        (Prod.map id (MeasurableEquiv.prodAssoc.symm :
          (β × (γ × δ)) ≃ᵐ ((β × γ) × δ)))
        (μ.prod (ν.prod (ρ.prod τ))) (μ.prod ((ν.prod ρ).prod τ)) := by
      exact (MeasurePreserving.id μ).prod
        (MeasurePreserving.symm _ (measurePreserving_prodAssoc ν ρ τ))
    have h3 : MeasurePreserving
        (Prod.map id (Prod.map Prod.swap id))
        (μ.prod ((ν.prod ρ).prod τ)) (μ.prod ((ρ.prod ν).prod τ)) := by
      exact (MeasurePreserving.id μ).prod
        ((MeasureTheory.Measure.measurePreserving_swap
          (μ := ν) (ν := ρ)).prod (MeasurePreserving.id τ))
    have h4 : MeasurePreserving
        (Prod.map id (MeasurableEquiv.prodAssoc : ((γ × β) × δ) ≃ᵐ (γ × β × δ)))
        (μ.prod ((ρ.prod ν).prod τ)) (μ.prod (ρ.prod (ν.prod τ))) :=
      (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν τ)
    have h5 : MeasurePreserving
        (MeasurableEquiv.prodAssoc.symm :
          (α × (γ × (β × δ))) ≃ᵐ ((α × γ) × (β × δ)))
        (μ.prod (ρ.prod (ν.prod τ))) ((μ.prod ρ).prod (ν.prod τ)) :=
      MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ρ (ν.prod τ))
    have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
    simpa [swap4, Function.comp_def, Prod.map, MeasurableEquiv.prodAssoc] using hcomp
  have h23 : MeasurePreserving
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (p.1, swap4 p.2))
      unitSqMeasure3
      ((μ.prod μ).prod ((μ.prod μ).prod (μ.prod μ))) := by
    rw [unitSqMeasure3, hμ]
    exact (MeasurePreserving.id (μ.prod μ)).prod (hswap4 μ μ μ μ)
  have h123 : MeasurePreserving
      (fun q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) => swap4 q)
      ((μ.prod μ).prod ((μ.prod μ).prod (μ.prod μ)))
      ((μ.prod (μ.prod μ)).prod (μ.prod (μ.prod μ))) :=
    hswap4 μ μ (μ.prod μ) (μ.prod μ)
  have hcomp := h123.comp h23
  simpa [μ, swap4, Function.comp_def] using hcomp

theorem integral_unitCube3_eq_iterated (g : ℝ × ℝ × ℝ → ℝ) (hg : Continuous g) :
    ∫ y, g y
        ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) =
      ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, g (y₁, y₂, y₃) := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμI2 : μI.prod μI = volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    dsimp [μI]
    rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
  have hμI3 : μI.prod (μI.prod μI) =
      volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    dsimp [μI]
    rw [MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.prod_restrict,
      ← MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.volume_eq_prod]
  have hgi : Integrable g (μI.prod (μI.prod μI)) := by
    rw [hμI3]
    exact (hg.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).integrable
  have hgi_section (y₁ : ℝ) :
      Integrable (fun z : ℝ × ℝ => g (y₁, z.2, z.1)) (μI.prod μI) := by
    rw [hμI2]
    have hcont : Continuous (fun z : ℝ × ℝ => g (y₁, z.2, z.1)) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).integrable
  have hIcc (f : ℝ → ℝ) : (∫ y, f y ∂μI) = ∫ y in (0 : ℝ)..1, f y := by
    dsimp [μI]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hinner (y₁ : ℝ) :
      (∫ z, g (y₁, z.1, z.2) ∂μI.prod μI) =
        ∫ y₃ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, g (y₁, y₂, y₃) := by
    let f : ℝ × ℝ → ℝ := fun z => g (y₁, z.2, z.1)
    have hswap : (∫ z, g (y₁, z.1, z.2) ∂μI.prod μI) = ∫ z, f z ∂μI.prod μI := by
      have h := MeasureTheory.integral_prod_swap (μ := μI) (ν := μI) f
      simpa [f] using h
    rw [hswap, MeasureTheory.integral_prod f (hgi_section y₁)]
    simp_rw [hIcc]
    rfl
  change (∫ y, g y ∂μI.prod (μI.prod μI)) = _
  rw [MeasureTheory.integral_prod g hgi]
  simp_rw [hinner]
  exact hIcc _

theorem setIntegral_unitSqMeasure3_splitXY (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S)
    (f : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (hf : Continuous f) :
    ∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | (p.1.1, p.2.1.1, p.2.2.1) ∈ S},
        f p ∂unitSqMeasure3 =
      ∫ x in S, (∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
          f ((x.1, y₁), (x.2.1, y₂), (x.2.2, y₃)))
        ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) := by
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μI3 : Measure (ℝ × ℝ × ℝ) := μI.prod (μI.prod μI)
  let e : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    { toFun := fun p => ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2))
      invFun := fun q => ((q.1.1, q.2.1), (q.1.2.1, q.2.2.1), (q.1.2.2, q.2.2.2))
      left_inv := by
        rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨x₃, y₃⟩⟩
        rfl
      right_inv := by
        rintro ⟨⟨x₁, x₂, x₃⟩, ⟨y₁, y₂, y₃⟩⟩
        rfl
      measurable_toFun := by measurability
      measurable_invFun := by measurability }
  let F : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) → ℝ := fun z =>
    f ((z.1.1, z.2.1), (z.1.2.1, z.2.2.1), (z.1.2.2, z.2.2.2))
  have he_mp : MeasurePreserving e unitSqMeasure3 (μI3.prod μI3) := by
    simpa [e, μI3, μI] using measurePreserving_splitXY_unitSq3
  have he_emb : MeasurableEmbedding e := e.measurableEmbedding
  have hA : {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      (p.1.1, p.2.1.1, p.2.2.1) ∈ S} = e ⁻¹' (S ×ˢ Set.univ) := by
    ext p
    simp [e]
  have hpre := he_mp.setIntegral_preimage_emb he_emb F (S ×ˢ Set.univ)
  have hpre' : (∫ p in e ⁻¹' (S ×ˢ Set.univ), f p ∂unitSqMeasure3) =
      ∫ z in S ×ˢ Set.univ, F z ∂(μI3.prod μI3) := by
    simpa [F, e] using hpre
  have hF_cont : Continuous F := by
    apply hf.comp
    fun_prop
  let K3 : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hK3 : IsCompact K3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hμI3 : μI3 = volume.restrict K3 := by
    simp only [μI3, μI, K3, Measure.prod_restrict, Measure.volume_eq_prod]
  have hF_on : IntegrableOn F (K3 ×ˢ K3) (volume.prod volume) :=
    hF_cont.continuousOn.integrableOn_compact (hK3.prod hK3)
  have hF_int_all : Integrable F (μI3.prod μI3) := by
    have hprod : μI3.prod μI3 = (volume.prod volume).restrict (K3 ×ˢ K3) := by
      rw [hμI3, Measure.prod_restrict]
    rw [hprod]
    exact hF_on
  have hF_int_on : IntegrableOn F (S ×ˢ Set.univ) (μI3.prod μI3) :=
    hF_int_all.integrableOn
  rw [hA, hpre', setIntegral_prod F hF_int_on]
  simp only [setIntegral_univ]
  have hinner (x : ℝ × ℝ × ℝ) :
      (∫ y, F (x, y) ∂μI3) =
        ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1,
          f ((x.1, y₁), (x.2.1, y₂), (x.2.2, y₃)) := by
    have hg : Continuous (fun y : ℝ × ℝ × ℝ => F (x, y)) := by
      fun_prop
    have hi := integral_unitCube3_eq_iterated (fun y : ℝ × ℝ × ℝ => F (x, y)) hg
    simpa [F, μI3, μI] using hi
  simp_rw [hinner]
  rfl

theorem setIntegral_ordered_x_eq_iterated (g : ℝ → ℝ → ℝ → ℝ)
    (hg : IntegrableOn (fun x : ℝ × ℝ × ℝ => g x.1 x.2.1 x.2.2)
      {x : ℝ × ℝ × ℝ | x.1 < x.2.1 ∧ x.2.1 < x.2.2}
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))))) :
    ∫ x in {x : ℝ × ℝ × ℝ | x.1 < x.2.1 ∧ x.2.1 < x.2.2}, g x.1 x.2.1 x.2.2
        ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
            ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) =
      ∫ x₁ in (0 : ℝ)..1, ∫ x₃ in x₁..1, ∫ x₂ in x₁..x₃, g x₁ x₂ x₃ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℝ × ℝ × ℝ → ℝ := fun x => g x.1 x.2.1 x.2.2
  let D : Set (ℝ × ℝ × ℝ) := {x | x.1 < x.2.1 ∧ x.2.1 < x.2.2}
  let H : ℝ → ℝ → ℝ := fun a b => ∫ x in a..b, g a x b
  have hD : MeasurableSet D := by
    exact (measurableSet_lt measurable_fst
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd))
  change IntegrableOn f D (μ.prod (μ.prod μ)) at hg
  have hF : Integrable (D.indicator f) (μ.prod (μ.prod μ)) :=
    hg.integrable_indicator hD
  have inner_eq (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
      (hab : a ≤ b) :
      (∫ x, D.indicator f (a, x, b) ∂μ) = ∫ x in a..b, g a x b := by
    rw [intervalIntegral.integral_of_le hab]
    rw [← MeasureTheory.setIntegral_congr_set
      (MeasureTheory.Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    change (∫ x, D.indicator f (a, x, b) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = _
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · by_cases hxo : a < x ∧ x < b
      · have hxi : x ∈ Set.Ioo a b := hxo
        simp [Set.indicator, hx, hxo, hxi, D, f]
      · have hxi : x ∉ Set.Ioo a b := hxo
        simp [Set.indicator, hx, hxo, hxi, D, f]
    · have hxi : x ∉ Set.Ioo a b := by
        intro hxi
        apply hx
        exact ⟨le_trans ha.1 (le_of_lt hxi.1), le_trans (le_of_lt hxi.2) hb.2⟩
      simp [Set.indicator, hx, hxi, D, f]
  have h_inner : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      (∫ x, D.indicator f (a, x, b) ∂μ) = if a < b then H a b else 0 := by
    intro a b ha hb
    by_cases hab : a < b
    · simp only [hab, if_true]
      exact inner_eq a b ha hb hab.le
    · have hnone : ∀ x : ℝ, ¬ (a < x ∧ x < b) := by
        intro x hx
        linarith
      simp [D, f, Set.indicator, hnone, hab, H]
  have h_mid : ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      (∫ b, (∫ x, D.indicator f (a, x, b) ∂μ) ∂μ) = ∫ b in a..1, H a b := by
    intro a ha
    have hae : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1 := MeasureTheory.ae_restrict_mem measurableSet_Icc
    have heq : (fun b => ∫ x, D.indicator f (a, x, b) ∂μ) =ᵐ[μ]
        (fun b => if a < b then H a b else 0) := by
      filter_upwards [hae] with b hb
      exact h_inner a b ha hb
    rw [MeasureTheory.integral_congr_ae heq]
    rw [intervalIntegral.integral_of_le ha.2]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    change (∫ b, (if a < b then H a b else 0) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = _
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with b
    by_cases hb : b ∈ Set.Icc (0 : ℝ) 1
    · by_cases hab : a < b
      · have hb' : b ∈ Set.Ioc a 1 := ⟨hab, hb.2⟩
        simp [Set.indicator, hb, hab, hb']
      · have hb' : b ∉ Set.Ioc a 1 := by simp [hab]
        simp [Set.indicator, hb, hab, hb']
    · have hb' : b ∉ Set.Ioc a 1 := by
        intro h
        exact hb ⟨le_trans ha.1 (le_of_lt h.1), h.2⟩
      simp [Set.indicator, hb, hb']
  rw [← MeasureTheory.integral_indicator hD]
  rw [MeasureTheory.integral_prod _ hF]
  have h_swap : (fun a => ∫ z, D.indicator f (a, z) ∂(μ.prod μ)) =ᵐ[μ]
      (fun a => ∫ b, ∫ x, D.indicator f (a, (x, b)) ∂μ ∂μ) := by
    filter_upwards [hF.prod_right_ae] with a ha
    exact MeasureTheory.integral_prod_symm (fun z => D.indicator f (a, z)) ha
  rw [MeasureTheory.integral_congr_ae h_swap]
  have hae_outer : ∀ᵐ a ∂μ, a ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.ae_restrict_mem measurableSet_Icc
  have heq_outer : (fun a => ∫ b, (∫ x, D.indicator f (a, x, b) ∂μ) ∂μ) =ᵐ[μ]
      (fun a => ∫ b in a..1, H a b) := by
    filter_upwards [hae_outer] with a ha
    exact h_mid a ha
  rw [MeasureTheory.integral_congr_ae heq_outer]
  change (∫ a, (∫ b in a..1, H a b) ∂μ) = ∫ a in (0 : ℝ)..1, ∫ b in a..1, H a b
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.setIntegral_congr_set
    (f := fun a => ∫ b in a..1, H a b)
    (MeasureTheory.Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  trace_state
  done

theorem ordered_x_triArea_integral :
    ∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1},
        triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 =
      11 / 864 := by
  let S : Set (ℝ × ℝ × ℝ) := {x | x.1 < x.2.1 ∧ x.2.1 < x.2.2}
  let g : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ x₃ =>
    (x₃ - x₁) / 6 - (x₂ - x₁) * (x₃ - x₂) / (12 * (x₃ - x₁))
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let ν : Measure ℝ := volume.restrict I
  let μ : Measure (ℝ × ℝ × ℝ) := ν.prod (ν.prod ν)
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {x : ℝ × ℝ × ℝ | x.1 < x.2.1} :=
      measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
    have h2 : MeasurableSet {x : ℝ × ℝ × ℝ | x.2.1 < x.2.2} :=
      measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    exact h1.inter h2
  have hI : MeasurableSet I := by
    exact measurableSet_Icc
  haveI : IsFiniteMeasure ν := by
    dsimp [ν]
    rw [isFiniteMeasure_restrict]
    exact measure_Icc_lt_top.ne
  haveI : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hμ_eq : μ = (volume.prod (volume.prod volume)).restrict (I ×ˢ (I ×ˢ I)) := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict, Measure.prod_restrict]
  have hcube_mem : ∀ᵐ x ∂μ, x ∈ I ×ˢ (I ×ˢ I) := by
    rw [hμ_eq]
    exact ae_restrict_mem (hI.prod (hI.prod hI))
  have hcube : ∀ᵐ x ∂μ,
      x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        x.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hcube_mem] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have hg_cont : ContinuousOn (fun x : ℝ × ℝ × ℝ => g x.1 x.2.1 x.2.2) S := by
    have h1 : ContinuousOn (fun x : ℝ × ℝ × ℝ => (x.2.2 - x.1) / 6) S :=
      ((continuous_snd.comp continuous_snd).sub continuous_fst).continuousOn.div_const 6
    have h2 : ContinuousOn (fun x : ℝ × ℝ × ℝ =>
        (x.2.1 - x.1) * (x.2.2 - x.2.1)) S :=
      (((continuous_fst.comp continuous_snd).sub continuous_fst).mul
        ((continuous_snd.comp continuous_snd).sub
          (continuous_fst.comp continuous_snd))).continuousOn
    have h3 : ContinuousOn (fun x : ℝ × ℝ × ℝ => 12 * (x.2.2 - x.1)) S :=
      (continuous_const.mul
        ((continuous_snd.comp continuous_snd).sub continuous_fst)).continuousOn
    have h0 : ∀ x ∈ S, (fun x : ℝ × ℝ × ℝ => 12 * (x.2.2 - x.1)) x ≠ 0 := by
      intro x hx
      have hpos : 0 < x.2.2 - x.1 := by
        dsimp [S] at hx
        linarith [hx.1, hx.2]
      nlinarith
    convert h1.sub (h2.div h3 h0) using 1 <;> ext x <;> rfl
  have hbound : ∀ x : ℝ × ℝ × ℝ, x ∈ S →
      x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        x.2.2 ∈ Set.Icc (0 : ℝ) 1 →
      ‖g x.1 x.2.1 x.2.2‖ ≤ 1 := by
    intro x hxS hxI
    have hxS' : x.1 < x.2.1 ∧ x.2.1 < x.2.2 := hxS
    have ha : 0 < x.2.1 - x.1 := sub_pos.mpr hxS'.1
    have hb : 0 < x.2.2 - x.2.1 := sub_pos.mpr hxS'.2
    have hd : 0 < x.2.2 - x.1 := by linarith
    have hd1 : x.2.2 - x.1 ≤ 1 := by
      have h1 : (0 : ℝ) ≤ x.1 := hxI.1.1
      have h3 : x.2.2 ≤ 1 := hxI.2.2.2
      linarith
    have hab : (x.2.1 - x.1) * (x.2.2 - x.2.1) ≤ (x.2.2 - x.1) ^ 2 := by
      nlinarith [sq_nonneg (x.2.1 - x.1), sq_nonneg (x.2.2 - x.2.1),
        mul_nonneg ha.le hb.le]
    have hq_nonneg : 0 ≤ (x.2.1 - x.1) * (x.2.2 - x.2.1) / (12 * (x.2.2 - x.1)) := by
      positivity
    have hq_le : (x.2.1 - x.1) * (x.2.2 - x.2.1) / (12 * (x.2.2 - x.1)) ≤
        (x.2.2 - x.1) / 12 := by
      apply (div_le_iff₀ (by positivity : 0 < 12 * (x.2.2 - x.1))).2
      nlinarith [hab]
    have hG_nonneg : 0 ≤ g x.1 x.2.1 x.2.2 := by
      dsimp [g]
      linarith [hq_le, hd.le]
    have hG_le : g x.1 x.2.1 x.2.2 ≤ 1 := by
      dsimp [g]
      have hdle : (x.2.2 - x.1) / 6 ≤ 1 / 6 := by linarith
      linarith [hq_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg hG_nonneg]
    linarith
  have hg_int : IntegrableOn (fun x : ℝ × ℝ × ℝ => g x.1 x.2.1 x.2.2) S μ := by
    apply IntegrableOn.of_bound (measure_lt_top μ S) (hg_cont.aestronglyMeasurable hS) 1
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hcube] with x hxS hxI
    exact hbound x hxS hxI
  have htri_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      triArea p.1 p.2.1 p.2.2) := by
    unfold triArea orient
    fun_prop
  have hset : {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1} =
      {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        (p.1.1, p.2.1.1, p.2.2.1) ∈ S} := rfl
  rw [hset, setIntegral_unitSqMeasure3_splitXY S hS _ htri_cont]
  have hcongr : Set.EqOn
      (fun x : ℝ × ℝ × ℝ => ∫ y₁ in (0 : ℝ)..1, ∫ y₃ in (0 : ℝ)..1,
        ∫ y₂ in (0 : ℝ)..1, triArea (x.1, y₁) (x.2.1, y₂) (x.2.2, y₃))
      (fun x : ℝ × ℝ × ℝ => g x.1 x.2.1 x.2.2) S := by
    intro x hx
    exact integral_triArea_y_fixed_x hx.1 hx.2
  rw [setIntegral_congr_fun hS hcongr]
  change ∫ x in S, g x.1 x.2.1 x.2.2 ∂μ = 11 / 864
  rw [setIntegral_ordered_x_eq_iterated g hg_int]
  exact integral_x_ordered

theorem unitSqMeasure3_x_ties_zero :
    unitSqMeasure3 {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      p.1.1 = p.2.1.1 ∨ p.1.1 = p.2.2.1 ∨ p.2.1.1 = p.2.2.1} = 0 := by
  letI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  have hvol (a : ℝ) :
      (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = a} = 0 := by
    rw [show {p : ℝ × ℝ | p.1 = a} = {a} ×ˢ (Set.univ : Set ℝ) by
      ext p
      simp]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_singleton]
    simp
  have hfiber (a : ℝ) : unitSqMeasure {p : ℝ × ℝ | p.1 = a} = 0 := by
    unfold unitSqMeasure
    exact le_antisymm
      (le_trans (MeasureTheory.Measure.restrict_apply_le _ _) (le_of_eq (hvol a)))
      bot_le
  have hfiber_left (a : ℝ) : unitSqMeasure {p : ℝ × ℝ | a = p.1} = 0 := by
    simpa [eq_comm] using hfiber a
  have hdiag :
      (unitSqMeasure.prod unitSqMeasure)
        {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 = q.2.1} = 0 := by
    apply MeasureTheory.Measure.measure_prod_null_of_ae_null
    · exact measurableSet_eq_fun (measurable_fst.fst) (measurable_snd.fst)
    · filter_upwards with b
      simpa [eq_comm] using hfiber b.1
  have h12 :
      unitSqMeasure3 {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        p.1.1 = p.2.1.1} = 0 := by
    unfold unitSqMeasure3
    apply MeasureTheory.Measure.measure_prod_null_of_ae_null
    · exact measurableSet_eq_fun (measurable_fst.fst) (measurable_snd.fst.fst)
    · filter_upwards with a
      rw [show Prod.mk a ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
            p.1.1 = p.2.1.1} =
          {b : ℝ × ℝ | a.1 = b.1} ×ˢ (Set.univ : Set (ℝ × ℝ)) by
        ext q
        simp]
      rw [MeasureTheory.Measure.prod_prod, hfiber_left]
      simp
  have h13 :
      unitSqMeasure3 {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        p.1.1 = p.2.2.1} = 0 := by
    unfold unitSqMeasure3
    apply MeasureTheory.Measure.measure_prod_null_of_ae_null
    · exact measurableSet_eq_fun (measurable_fst.fst) (measurable_snd.snd.fst)
    · filter_upwards with a
      rw [show Prod.mk a ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
            p.1.1 = p.2.2.1} =
          (Set.univ : Set (ℝ × ℝ)) ×ˢ {c : ℝ × ℝ | a.1 = c.1} by
        ext q
        simp]
      rw [MeasureTheory.Measure.prod_prod, hfiber_left]
      simp
  have h23 :
      unitSqMeasure3 {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        p.2.1.1 = p.2.2.1} = 0 := by
    unfold unitSqMeasure3
    apply MeasureTheory.Measure.measure_prod_null_of_ae_null
    · exact measurableSet_eq_fun (measurable_snd.fst.fst) (measurable_snd.snd.fst)
    · filter_upwards with a
      simpa using hdiag
  rw [show {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
        p.1.1 = p.2.1.1 ∨ p.1.1 = p.2.2.1 ∨ p.2.1.1 = p.2.2.1} =
      {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.1.1} ∪
        {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 = p.2.2.1} ∪
        {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.1.1 = p.2.2.1} by
    ext p
    simp [or_assoc]]
  exact measure_union_null (measure_union_null h12 h13) h23

theorem integral_triArea_six_orderings :
    (∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1}, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 864) ∧
    (∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.2.1 ∧ p.2.2.1 < p.2.1.1}, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 864) ∧
    (∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.1.1 < p.1.1 ∧ p.1.1 < p.2.2.1}, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 864) ∧
    (∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < p.1.1}, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 864) ∧
    (∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.2.1 < p.1.1 ∧ p.1.1 < p.2.1.1}, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 864) ∧
    (∫ p in {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | p.2.2.1 < p.2.1.1 ∧ p.2.1.1 < p.1.1}, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 864) := by
  letI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  let s12 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p => (p.2.1, p.1, p.2.2)
  let s23 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun p => (p.1, p.2.2, p.2.1)
  let g : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => triArea p.1 p.2.1 p.2.2
  let O1 : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1}
  let O2 : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | p.1.1 < p.2.2.1 ∧ p.2.2.1 < p.2.1.1}
  let O3 : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | p.2.1.1 < p.1.1 ∧ p.1.1 < p.2.2.1}
  let O4 : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < p.1.1}
  let O5 : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | p.2.2.1 < p.1.1 ∧ p.1.1 < p.2.1.1}
  let O6 : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | p.2.2.1 < p.2.1.1 ∧ p.2.1.1 < p.1.1}
  have h12_orient (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by
    simp only [orient]
    ring
  have h23_orient (a b c : ℝ × ℝ) : orient a c b = -orient a b c := by
    simp only [orient]
    ring
  have h12_area (a b c : ℝ × ℝ) : triArea b a c = triArea a b c := by
    unfold triArea
    rw [h12_orient, abs_neg]
  have h23_area (a b c : ℝ × ℝ) : triArea a c b = triArea a b c := by
    unfold triArea
    rw [h23_orient, abs_neg]
  have h12_area' (p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : g (s12 p) = g p := by
    exact h12_area p.1 p.2.1 p.2.2
  have h23_area' (p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : g (s23 p) = g p := by
    exact h23_area p.1 p.2.1 p.2.2
  have h23_mp : MeasurePreserving s23 unitSqMeasure3 unitSqMeasure3 := by
    have h := (MeasurePreserving.id unitSqMeasure).prod
      (MeasureTheory.Measure.measurePreserving_swap
        (μ := unitSqMeasure) (ν := unitSqMeasure))
    have heq : s23 = Prod.map id Prod.swap := rfl
    rw [heq]
    exact h
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure) unitSqMeasure3 := by
    simpa [unitSqMeasure3] using
      (measurePreserving_prodAssoc unitSqMeasure unitSqMeasure unitSqMeasure)
  have hAssoc_symm : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)).symm
      unitSqMeasure3 ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure) :=
    hAssoc.symm _
  have hmid : MeasurePreserving (Prod.map Prod.swap id)
      ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure)
      ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure) := by
    exact (MeasureTheory.Measure.measurePreserving_swap
      (μ := unitSqMeasure) (ν := unitSqMeasure)).prod
        (MeasurePreserving.id unitSqMeasure)
  have h12_mp : MeasurePreserving s12 unitSqMeasure3 unitSqMeasure3 := by
    have h := (hAssoc.comp hmid).comp hAssoc_symm
    simpa [s12, Function.comp_def, MeasurableEquiv.prodAssoc] using h
  have h12_emb : MeasurableEmbedding s12 := by
    let e : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      { toFun := s12
        invFun := s12
        left_inv := by intro p; rfl
        right_inv := by intro p; rfl
        measurable_toFun := by
          dsimp [s12]
          fun_prop
        measurable_invFun := by
          dsimp [s12]
          fun_prop }
    exact e.measurableEmbedding
  have h23_emb : MeasurableEmbedding s23 := by
    let e : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      { toFun := s23
        invFun := s23
        left_inv := by intro p; rfl
        right_inv := by intro p; rfl
        measurable_toFun := by
          dsimp [s23]
          fun_prop
        measurable_invFun := by
          dsimp [s23]
          fun_prop }
    exact e.measurableEmbedding
  have key_of (f : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (hf : MeasurePreserving f unitSqMeasure3 unitSqMeasure3)
      (he : MeasurableEmbedding f) (harea : ∀ p, g (f p) = g p)
      (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (hpre : f ⁻¹' O1 = S) :
      (∫ p in S, g p ∂unitSqMeasure3) = 11 / 864 := by
    calc
      (∫ p in S, g p ∂unitSqMeasure3) = ∫ p in f ⁻¹' O1, g (f p) ∂unitSqMeasure3 := by
        rw [hpre]
        simp_rw [harea]
      _ = ∫ q in O1, g q ∂unitSqMeasure3 :=
        hf.setIntegral_preimage_emb he g O1
      _ = 11 / 864 := by
        simpa [O1, g] using ordered_x_triArea_integral
  have h1 : (∫ p in O1, g p ∂unitSqMeasure3) = 11 / 864 := by
    simpa [O1, g] using ordered_x_triArea_integral
  have h2 : (∫ p in O2, g p ∂unitSqMeasure3) = 11 / 864 := by
    apply key_of s23 h23_mp h23_emb h23_area' O2
    ext p
    rfl
  have h3 : (∫ p in O3, g p ∂unitSqMeasure3) = 11 / 864 := by
    apply key_of s12 h12_mp h12_emb h12_area' O3
    ext p
    rfl
  have h4_area : ∀ p, g ((s23 ∘ s12) p) = g p := by
    intro p
    exact (h23_area' (s12 p)).trans (h12_area' p)
  have h4 : (∫ p in O4, g p ∂unitSqMeasure3) = 11 / 864 := by
    apply key_of (s23 ∘ s12) (h23_mp.comp h12_mp) (h23_emb.comp h12_emb) h4_area O4
    ext p
    rfl
  have h5_area : ∀ p, g ((s12 ∘ s23) p) = g p := by
    intro p
    exact (h12_area' (s23 p)).trans (h23_area' p)
  have h5 : (∫ p in O5, g p ∂unitSqMeasure3) = 11 / 864 := by
    apply key_of (s12 ∘ s23) (h12_mp.comp h23_mp) (h12_emb.comp h23_emb) h5_area O5
    ext p
    rfl
  have h6_area : ∀ p, g ((s12 ∘ s23 ∘ s12) p) = g p := by
    intro p
    exact ((h12_area' (s23 (s12 p))).trans (h23_area' (s12 p))).trans (h12_area' p)
  have h6 : (∫ p in O6, g p ∂unitSqMeasure3) = 11 / 864 := by
    apply key_of (s12 ∘ s23 ∘ s12) (h12_mp.comp (h23_mp.comp h12_mp))
      (h12_emb.comp (h23_emb.comp h12_emb)) h6_area O6
    ext p
    rfl
  exact ⟨by simpa [O1, g] using h1, by simpa [O2, g] using h2,
    by simpa [O3, g] using h3, by simpa [O4, g] using h4,
    by simpa [O5, g] using h5, by simpa [O6, g] using h6⟩

theorem expected_triArea_unitSq :
    ∫ p, triArea p.1 p.2.1 p.2.2 ∂unitSqMeasure3 = 11 / 144 := by
  let f : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun p => triArea p.1 p.2.1 p.2.2
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := unitSq ×ˢ (unitSq ×ˢ unitSq)
  have hμ : unitSqMeasure3 = volume.restrict K := by
    dsimp [K]
    rw [unitSqMeasure3, unitSqMeasure, Measure.prod_restrict, Measure.prod_restrict,
      ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  have hunit : IsCompact unitSq := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact K := hunit.prod (hunit.prod hunit)
  have hf_cont : Continuous f := by
    dsimp [f]
    unfold triArea orient
    fun_prop
  have hf_int : Integrable f unitSqMeasure3 := by
    rw [hμ]
    exact hf_cont.continuousOn.integrableOn_compact hK
  let S : Fin 6 → Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    ![{p | p.1.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1},
      {p | p.1.1 < p.2.2.1 ∧ p.2.2.1 < p.2.1.1},
      {p | p.2.1.1 < p.1.1 ∧ p.1.1 < p.2.2.1},
      {p | p.2.1.1 < p.2.2.1 ∧ p.2.2.1 < p.1.1},
      {p | p.2.2.1 < p.1.1 ∧ p.1.1 < p.2.1.1},
      {p | p.2.2.1 < p.2.1.1 ∧ p.2.1.1 < p.1.1}]
  have hS_meas : ∀ i, MeasurableSet (S i) := by
    intro i
    fin_cases i <;> simp [S] <;> measurability
  have hS_disj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try {exact (hij rfl).elim}
    all_goals
      apply Set.disjoint_left.mpr
      intro p hp hq
      simp [S] at hp hq
      linarith
  have hS_int : ∀ i, IntegrableOn f (S i) unitSqMeasure3 := fun _ => hf_int.integrableOn
  have hUnion :
      (∫ p in ⋃ i, S i, f p ∂unitSqMeasure3) =
        ∑ i, ∫ p in S i, f p ∂unitSqMeasure3 :=
    MeasureTheory.integral_iUnion_fintype hS_meas hS_disj hS_int
  have hT : unitSqMeasure3 {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      p.1.1 = p.2.1.1 ∨ p.1.1 = p.2.2.1 ∨ p.2.1.1 = p.2.2.1} = 0 :=
    unitSqMeasure3_x_ties_zero
  have hU_compl : unitSqMeasure3 (⋃ i, S i)ᶜ = 0 := by
    apply measure_mono_null (t := {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      p.1.1 = p.2.1.1 ∨ p.1.1 = p.2.2.1 ∨ p.2.1.1 = p.2.2.1}) _ hT
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hp
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    simp [S] at h0 h1 h2 h3 h4 h5
    by_cases e12 : p.1.1 = p.2.1.1
    · exact Or.inl e12
    by_cases e13 : p.1.1 = p.2.2.1
    · exact Or.inr (Or.inl e13)
    by_cases e23 : p.2.1.1 = p.2.2.1
    · exact Or.inr (Or.inr e23)
    exfalso
    rcases lt_or_gt_of_ne e12 with h12 | h21
    · rcases lt_or_gt_of_ne e13 with h13 | h31
      · rcases lt_or_gt_of_ne e23 with h23 | h32
        · linarith [h0 h12]
        · linarith [h1 h13]
      · linarith [h4 h31]
    · rcases lt_or_gt_of_ne e13 with h13 | h31
      · linarith [h2 h21]
      · rcases lt_or_gt_of_ne e23 with h23 | h32
        · linarith [h3 h23]
        · linarith [h5 h32]
  have hsplit := MeasureTheory.integral_add_compl (μ := unitSqMeasure3) (f := f)
    (MeasurableSet.iUnion hS_meas) hf_int
  rw [MeasureTheory.setIntegral_measure_zero f hU_compl, add_zero] at hsplit
  rw [← hsplit, hUnion]
  have hvals : ∀ i, ∫ p in S i, f p ∂unitSqMeasure3 = 11 / 864 := by
    intro i
    fin_cases i
    · simpa [f, S] using integral_triArea_six_orderings.1
    · simpa [f, S] using integral_triArea_six_orderings.2.1
    · simpa [f, S] using integral_triArea_six_orderings.2.2.1
    · simpa [f, S] using integral_triArea_six_orderings.2.2.2.1
    · simpa [f, S] using integral_triArea_six_orderings.2.2.2.2.1
    · simpa [f, S] using integral_triArea_six_orderings.2.2.2.2.2
  simp_rw [hvals]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem orient_syzygy (a b c d : ℝ × ℝ) :
    orient b c d - orient a c d + orient a b d - orient a b c = 0 := by
  unfold orient
  ring

theorem segsCross_iff_segsIntersectOpen {a b c d : ℝ × ℝ} (h : GeneralPosition a b c d) :
    SegsCross a b c d ↔ SegsIntersectOpen a b c d := by
  constructor
  · rintro ⟨hab, hcd⟩
    let A := orient a b c
    let B := orient a b d
    let C := orient c d a
    let E := orient c d b
    have hab' : A * B < 0 := by simpa [A, B] using hab
    have hcd' : C * E < 0 := by simpa [C, E] using hcd
    have hA : A ≠ 0 := by
      intro hA
      rw [hA, zero_mul] at hab'
      exact lt_irrefl _ hab'
    have hB : B ≠ 0 := by
      intro hB
      rw [hB, mul_zero] at hab'
      exact lt_irrefl _ hab'
    have hC : C ≠ 0 := by
      intro hC
      rw [hC, zero_mul] at hcd'
      exact lt_irrefl _ hcd'
    have hE : E ≠ 0 := by
      intro hE
      rw [hE, mul_zero] at hcd'
      exact lt_irrefl _ hcd'
    have hD1 : C - E ≠ 0 := by
      intro hCE
      have hCE' : C = E := sub_eq_zero.mp hCE
      have hcc : C * C < 0 := by simpa only [← hCE'] using hcd'
      nlinarith [sq_nonneg C]
    have hD2 : A - B ≠ 0 := by
      intro hAB
      have hAB' : A = B := sub_eq_zero.mp hAB
      have haa : A * A < 0 := by simpa only [← hAB'] using hab'
      nlinarith [sq_nonneg A]
    have ht : C / (C - E) ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.mem_Ioo]
      rcases mul_neg_iff.mp hcd' with ⟨hCpos, hEneg⟩ | ⟨hCneg, hEpos⟩
      · have hden : 0 < C - E := sub_pos.mpr (by linarith)
        exact ⟨div_pos hCpos hden, (div_lt_one hden).mpr (by linarith)⟩
      · have hden : C - E < 0 := sub_neg.mpr (by linarith)
        exact ⟨div_pos_of_neg_of_neg hCneg hden, (div_lt_one_of_neg hden).mpr (by linarith)⟩
    have hs : A / (A - B) ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.mem_Ioo]
      rcases mul_neg_iff.mp hab' with ⟨hApos, hBneg⟩ | ⟨hAneg, hBpos⟩
      · have hden : 0 < A - B := sub_pos.mpr (by linarith)
        exact ⟨div_pos hApos hden, (div_lt_one hden).mpr (by linarith)⟩
      · have hden : A - B < 0 := sub_neg.mpr (by linarith)
        exact ⟨div_pos_of_neg_of_neg hAneg hden, (div_lt_one_of_neg hden).mpr (by linarith)⟩
    have hD : B - A ≠ 0 := by
      intro hz
      apply hD2
      linarith
    have hCED : C - E = B - A := by
      dsimp only [A, B, C, E]
      simp only [orient]
      ring
    have hABD : A - B = -(B - A) := by ring
    have ht' : C / (B - A) ∈ Set.Ioo (0 : ℝ) 1 := by rwa [← hCED]
    have hs' : -A / (B - A) ∈ Set.Ioo (0 : ℝ) 1 := by
      have heq : A / (A - B) = -A / (B - A) := by
        rw [hABD, div_neg, neg_div]
      rwa [← heq]
    have hD' : orient a b d - orient a b c ≠ 0 := by simpa [A, B] using hD
    refine ⟨C / (B - A), ht', -A / (B - A), hs', ?_, ?_⟩
    · dsimp only [A, B, C, E]
      field_simp [hD']
      simp only [orient]
      ring
    · dsimp only [A, B, C, E]
      field_simp [hD']
      simp only [orient]
      ring
  · rintro ⟨t, ht, s, hs, hx, hy⟩
    rw [Set.mem_Ioo] at ht hs
    let A := orient a b c
    let B := orient a b d
    let C := orient c d a
    let E := orient c d b
    have hAB : (1 - s) * A + s * B = 0 := by
      dsimp only [A, B]
      simp only [orient]
      linear_combination (b.2 - a.2) * hx - (b.1 - a.1) * hy
    have hCE : (1 - t) * C + t * E = 0 := by
      dsimp only [C, E]
      simp only [orient]
      linear_combination -(d.2 - c.2) * hx + (d.1 - c.1) * hy
    have hDelta : C - E = B - A := by
      dsimp only [A, B, C, E]
      simp only [orient]
      ring
    have hAexpr : A = -s * (B - A) := by
      linear_combination hAB
    have hBexpr : B = (1 - s) * (B - A) := by
      linear_combination hAB
    have hCexpr : C = t * (B - A) := by
      linear_combination hCE + t * hDelta
    have hEexpr : E = -(1 - t) * (B - A) := by
      linear_combination hCE + t * hDelta - hDelta
    have hDne : B - A ≠ 0 := by
      intro hz
      have hA0 : A = 0 := by simpa [hz] using hAexpr
      apply h.1
      simpa [A] using hA0
    have hDsq : 0 < (B - A) * (B - A) := mul_self_pos.mpr hDne
    constructor
    · have hsprod : 0 < s * (1 - s) := mul_pos hs.1 (sub_pos.mpr hs.2)
      have hprod : A * B = -(s * (1 - s)) * ((B - A) * (B - A)) := by
        calc
          A * B = (-s * (B - A)) * B := congrArg (fun x => x * B) hAexpr
          _ = (-s * (B - A)) * ((1 - s) * (B - A)) :=
            congrArg (fun x => (-s * (B - A)) * x) hBexpr
          _ = -(s * (1 - s)) * ((B - A) * (B - A)) := by ring
      have hab' : A * B < 0 := by
        rw [hprod]
        nlinarith [mul_pos hsprod hDsq]
      simpa [A, B] using hab'
    · have htprod : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
      have hprod : C * E = -(t * (1 - t)) * ((B - A) * (B - A)) := by
        calc
          C * E = (t * (B - A)) * E := congrArg (fun x => x * E) hCexpr
          _ = (t * (B - A)) * (-(1 - t) * (B - A)) :=
            congrArg (fun x => (t * (B - A)) * x) hEexpr
          _ = -(t * (1 - t)) * ((B - A) * (B - A)) := by ring
      have hcd' : C * E < 0 := by
        rw [hprod]
        nlinarith [mul_pos htprod hDsq]
      simpa [C, E] using hcd'

theorem generalPosition_seven_way_partition {a b c d : ℝ × ℝ} (h : GeneralPosition a b c d) :
    (if SegsCross a b c d then (1 : ℝ) else 0) +
    (if SegsCross a c b d then (1 : ℝ) else 0) +
    (if SegsCross a d b c then (1 : ℝ) else 0) +
    (if InOpenTriangle d a b c then (1 : ℝ) else 0) +
    (if InOpenTriangle c a b d then (1 : ℝ) else 0) +
    (if InOpenTriangle b a c d then (1 : ℝ) else 0) +
    (if InOpenTriangle a b c d then (1 : ℝ) else 0) = 1 := by
  have key : ∀ s1 s2 s3 s4 : ℝ, s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 → s4 ≠ 0 →
      s1 - s2 + s3 - s4 = 0 →
      (if s4 * s3 < 0 ∧ s2 * s1 < 0 then (1 : ℝ) else 0) +
      (if -s4 * s2 < 0 ∧ s3 * -s1 < 0 then (1 : ℝ) else 0) +
      (if -s3 * -s2 < 0 ∧ s4 * s1 < 0 then (1 : ℝ) else 0) +
      (if 0 < s3 * s4 ∧ 0 < s1 * s4 ∧ 0 < -s2 * s4 then (1 : ℝ) else 0) +
      (if 0 < s4 * s3 ∧ 0 < -s1 * s3 ∧ 0 < s2 * s3 then (1 : ℝ) else 0) +
      (if 0 < -s4 * s2 ∧ 0 < s1 * s2 ∧ 0 < s3 * s2 then (1 : ℝ) else 0) +
      (if 0 < s4 * s1 ∧ 0 < s2 * s1 ∧ 0 < -s3 * s1 then (1 : ℝ) else 0) = 1 := by
    intro s1 s2 s3 s4 h1 h2 h3 h4 hs
    rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;>
    rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
    simp [mul_neg_iff, mul_pos_iff, h1, h2, h3, h4,
      not_lt_of_ge (le_of_lt h1), not_lt_of_ge (le_of_lt h2),
      not_lt_of_ge (le_of_lt h3), not_lt_of_ge (le_of_lt h4)] <;>
    nlinarith only [hs, h1, h2, h3, h4]
  have h1 : orient b c d ≠ 0 := h.2.2.2
  have h2 : orient a c d ≠ 0 := h.2.2.1
  have h3 : orient a b d ≠ 0 := h.2.1
  have h4 : orient a b c ≠ 0 := h.1
  have hs : orient b c d - orient a c d + orient a b d - orient a b c = 0 :=
    orient_syzygy a b c d
  have e1 : orient c d a = orient a c d := by simp only [orient]; ring
  have e2 : orient c d b = orient b c d := by simp only [orient]; ring
  have e3 : orient a c b = -orient a b c := by simp only [orient]; ring
  have e4 : orient b d a = orient a b d := by simp only [orient]; ring
  have e5 : orient b d c = -orient b c d := by simp only [orient]; ring
  have e6 : orient a d b = -orient a b d := by simp only [orient]; ring
  have e7 : orient a d c = -orient a c d := by simp only [orient]; ring
  have e8 : orient b c a = orient a b c := by simp only [orient]; ring
  have e9 : orient c a d = -orient a c d := by simp only [orient]; ring
  have e10 : orient c a b = orient a b c := by simp only [orient]; ring
  have e11 : orient d a c = orient a c d := by simp only [orient]; ring
  have e12 : orient d a b = orient a b d := by simp only [orient]; ring
  have e13 : orient d b a = -orient a b d := by simp only [orient]; ring
  have e14 : orient d b c = orient b c d := by simp only [orient]; ring
  have hC1 : SegsCross a b c d ↔
      orient a b c * orient a b d < 0 ∧ orient a c d * orient b c d < 0 := by
    unfold SegsCross
    rw [e1, e2]
  have hC2 : SegsCross a c b d ↔
      (-orient a b c) * orient a c d < 0 ∧ orient a b d * (-orient b c d) < 0 := by
    unfold SegsCross
    rw [e3, e4, e5]
  have hC3 : SegsCross a d b c ↔
      (-orient a b d) * (-orient a c d) < 0 ∧ orient a b c * orient b c d < 0 := by
    unfold SegsCross
    rw [e6, e7, e8]
  have hTd : InOpenTriangle d a b c ↔
      0 < orient a b d * orient a b c ∧
      0 < orient b c d * orient a b c ∧
      0 < (-orient a c d) * orient a b c := by
    unfold InOpenTriangle
    rw [e8, e9, e10]
  have hTc : InOpenTriangle c a b d ↔
      0 < orient a b c * orient a b d ∧
      0 < (-orient b c d) * orient a b d ∧
      0 < orient a c d * orient a b d := by
    unfold InOpenTriangle
    rw [e5, e4, e11, e12]
  have hTb : InOpenTriangle b a c d ↔
      0 < (-orient a b c) * orient a c d ∧
      0 < orient b c d * orient a c d ∧
      0 < orient a b d * orient a c d := by
    unfold InOpenTriangle
    rw [e3, e2, e1, e12, e11]
  have hTa : InOpenTriangle a b c d ↔
      0 < orient a b c * orient b c d ∧
      0 < orient a c d * orient b c d ∧
      0 < (-orient a b d) * orient b c d := by
    unfold InOpenTriangle
    rw [e8, e1, e2, e13, e14]
  simp only [hC1, hC2, hC3, hTd, hTc, hTb, hTa]
  exact key _ _ _ _ h1 h2 h3 h4 hs

theorem unitSqMeasure_line_eq_zero {a b : ℝ × ℝ} (hab : a ≠ b) :
    unitSqMeasure {c : ℝ × ℝ | orient a b c = 0} = 0 := by
  let f : ℝ × ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun v => (b.1 - a.1) * v.2 - (b.2 - a.2) * v.1
      map_add' := by
        intro v w
        simp only [Prod.snd_add, Prod.fst_add]
        ring
      map_smul' := by
        intro c v
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
        ring }
  have hdiff : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra h
    push_neg at h
    exact hab (Prod.ext h.1 h.2)
  have hf : f ≠ 0 := by
    intro hf0
    rcases hdiff with h1 | h2
    · have h := LinearMap.congr_fun hf0 (0, 1)
      simp [f] at h
      apply h1
      linarith
    · have h := LinearMap.congr_fun hf0 (1, 0)
      simp [f] at h
      apply h2
      linarith
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro htop
    exact hf (LinearMap.ker_eq_top.mp htop)
  have hL : {c : ℝ × ℝ | orient a b c = 0} =
      (fun v : ℝ × ℝ => -a + v) ⁻¹' (LinearMap.ker f : Set (ℝ × ℝ)) := by
    ext c
    change orient a b c = 0 ↔ f (-a + c) = 0
    have heq : orient a b c = f (-a + c) := by
      simp [orient, f]
      ring
    rw [heq]
  have hvolK : volume (LinearMap.ker f : Set (ℝ × ℝ)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker f) hker
  have hvolL : volume {c : ℝ × ℝ | orient a b c = 0} = 0 := by
    rw [hL, MeasureTheory.measure_preimage_add]
    exact hvolK
  apply le_antisymm _ bot_le
  calc
    unitSqMeasure {c : ℝ × ℝ | orient a b c = 0} ≤
        volume {c : ℝ × ℝ | orient a b c = 0} :=
      MeasureTheory.Measure.restrict_apply_le _ _
    _ = 0 := hvolL

theorem unitSqMeasure_diag_eq_zero :
    (unitSqMeasure.prod unitSqMeasure) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} = 0 := by
  letI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h : (fun a => unitSqMeasure (Prod.mk a ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2})) =
      fun _ => 0 := by
    funext a
    rw [show Prod.mk a ⁻¹' {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} = {a} by
      ext b
      simp [eq_comm]]
    rw [unitSqMeasure, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  rw [h, lintegral_zero]

theorem collinear_measure_zero :
    unitSqMeasure3 {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | orient p.1 p.2.1 p.2.2 = 0} = 0 := by
  let μ : Measure (ℝ × ℝ) := unitSqMeasure
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | orient p.1 p.2.1 p.2.2 = 0}
  let T : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    (MeasurableEquiv.prodAssoc :
      ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ⁻¹' S
  haveI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  have h_orient : Measurable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => orient p.1 p.2.1 p.2.2) := by
    unfold orient
    fun_prop
  have hS : MeasurableSet S := by
    exact measurableSet_eq_fun h_orient measurable_const
  have hT : MeasurableSet T := by
    exact (MeasurableEquiv.measurableSet_preimage _).2 hS
  have hEq : ((μ.prod μ).prod μ) T = (μ.prod (μ.prod μ)) S :=
    (measurePreserving_prodAssoc μ μ μ).measure_preimage_equiv S
  change (μ.prod (μ.prod μ)) S = 0
  rw [← hEq]
  apply Measure.measure_prod_null_of_ae_null hT
  have hdiag : (μ.prod μ) {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1 = p.2} = 0 := by
    exact unitSqMeasure_diag_eq_zero
  have hne : ∀ᵐ x ∂(μ.prod μ), x.1 ≠ x.2 := by
    rw [ae_iff]
    simpa only [not_not] using hdiag
  filter_upwards [hne] with x hx
  have hline := unitSqMeasure_line_eq_zero (a := x.1) (b := x.2) hx
  change unitSqMeasure {c : ℝ × ℝ | orient x.1 x.2 c = 0} = 0
  exact hline

theorem inOpenTriangle_iff_barycentric {a b c d : ℝ × ℝ} (hne : orient a b c ≠ 0) :
    InOpenTriangle d a b c ↔
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧
        d = (a.1 + u * (b.1 - a.1) + v * (c.1 - a.1),
             a.2 + u * (b.2 - a.2) + v * (c.2 - a.2)) := by
  have hcyc_bca : orient b c a = orient a b c := by
    unfold orient
    ring
  have hcyc_cab : orient c a b = orient a b c := by
    unfold orient
    ring
  have hswap_acd : orient a c d = -orient c a d := by
    unfold orient
    ring
  have hΔ2 : 0 < (orient a b c) ^ 2 := sq_pos_of_ne_zero hne
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h₁' : 0 < orient a b d * orient a b c := h₁
    have h₂' : 0 < orient b c d * orient a b c := by
      rwa [← hcyc_bca]
    have h₃' : 0 < orient c a d * orient a b c := by
      rwa [← hcyc_cab]
    have hv : 0 < orient a b d / orient a b c := by
      have heq : orient a b d / orient a b c =
          (orient a b d * orient a b c) / (orient a b c) ^ 2 := by
        field_simp
        <;> ring
      rw [heq]
      exact div_pos h₁' hΔ2
    have hu : 0 < orient c a d / orient a b c := by
      have heq : orient c a d / orient a b c =
          (orient c a d * orient a b c) / (orient a b c) ^ 2 := by
        field_simp
        <;> ring
      rw [heq]
      exact div_pos h₃' hΔ2
    have hw : 0 < orient b c d / orient a b c := by
      have heq : orient b c d / orient a b c =
          (orient b c d * orient a b c) / (orient a b c) ^ 2 := by
        field_simp
        <;> ring
      rw [heq]
      exact div_pos h₂' hΔ2
    have hsyz : orient b c d + orient c a d + orient a b d = orient a b c := by
      have h := orient_syzygy a b c d
      rw [hswap_acd] at h
      linarith
    have hsum : orient c a d / orient a b c + orient a b d / orient a b c +
        orient b c d / orient a b c = 1 := by
      field_simp
      nlinarith [hsyz]
    refine ⟨orient c a d / orient a b c, orient a b d / orient a b c,
      hu, hv, ?_, ?_⟩
    · linarith
    · apply Prod.ext
      · dsimp
        field_simp
        unfold orient
        ring
      · dsimp
        field_simp
        unfold orient
        ring
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hd_abd : orient a b
        (a.1 + u * (b.1 - a.1) + v * (c.1 - a.1),
         a.2 + u * (b.2 - a.2) + v * (c.2 - a.2)) = v * orient a b c := by
      unfold orient
      ring
    have hd_bcd : orient b c
        (a.1 + u * (b.1 - a.1) + v * (c.1 - a.1),
         a.2 + u * (b.2 - a.2) + v * (c.2 - a.2)) = (1 - u - v) * orient a b c := by
      unfold orient
      ring
    have hd_cad : orient c a
        (a.1 + u * (b.1 - a.1) + v * (c.1 - a.1),
         a.2 + u * (b.2 - a.2) + v * (c.2 - a.2)) = u * orient a b c := by
      unfold orient
      ring
    have hw : 0 < 1 - u - v := by linarith
    simp only [InOpenTriangle]
    rw [hd_abd, hd_bcd, hd_cad, hcyc_bca, hcyc_cab]
    constructor
    · nlinarith [mul_pos hv hΔ2]
    constructor
    · nlinarith [mul_pos hw hΔ2]
    · nlinarith [mul_pos hu hΔ2]

theorem inOpenTriangle_subset_unitSq {a b c : ℝ × ℝ}
    (ha : a ∈ unitSq) (hb : b ∈ unitSq) (hc : c ∈ unitSq) (hne : orient a b c ≠ 0) :
    {d : ℝ × ℝ | InOpenTriangle d a b c} ⊆ unitSq := by
  rintro d hd
  rcases (inOpenTriangle_iff_barycentric hne).1 hd with ⟨u, v, hu, hv, huv, rfl⟩
  rcases ha with ⟨⟨ha10, ha11⟩, ⟨ha20, ha21⟩⟩
  rcases hb with ⟨⟨hb10, hb11⟩, ⟨hb20, hb21⟩⟩
  rcases hc with ⟨⟨hc10, hc11⟩, ⟨hc20, hc21⟩⟩
  have hw : 0 ≤ 1 - u - v := by linarith
  change (a.1 + u * (b.1 - a.1) + v * (c.1 - a.1)) ∈ Set.Icc (0 : ℝ) 1 ∧
    (a.2 + u * (b.2 - a.2) + v * (c.2 - a.2)) ∈ Set.Icc (0 : ℝ) 1
  constructor
  · constructor
    · nlinarith [mul_nonneg hw ha10, mul_nonneg hu.le hb10, mul_nonneg hv.le hc10]
    · nlinarith [mul_nonneg hw (sub_nonneg.mpr ha11),
        mul_nonneg hu.le (sub_nonneg.mpr hb11), mul_nonneg hv.le (sub_nonneg.mpr hc11)]
  · constructor
    · nlinarith [mul_nonneg hw ha20, mul_nonneg hu.le hb20, mul_nonneg hv.le hc20]
    · nlinarith [mul_nonneg hw (sub_nonneg.mpr ha21),
        mul_nonneg hu.le (sub_nonneg.mpr hb21), mul_nonneg hv.le (sub_nonneg.mpr hc21)]

theorem volume_openSimplex2 :
    volume {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} = ENNReal.ofReal (1 / 2) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < 1} :=
      measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
    exact h1.inter (h2.inter h3)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hmeas]
  have h_section :
      (fun x : ℝ => volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun x : ℝ => ENNReal.ofReal (1 - x)) := by
    funext x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} =
          Set.Ioo (0 : ℝ) (1 - x) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨_, hy0, hxy⟩
          exact ⟨hy0, by linarith⟩
        · rintro ⟨hy0, hy⟩
          exact ⟨hx.1, hy0, by linarith⟩
      rw [hset, Real.volume_Ioo, Set.indicator_of_mem hx]
      congr 1
      ring
    · have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hset, measure_empty]
      simp [hx]
  rw [h_section, MeasureTheory.lintegral_indicator measurableSet_Ioo]
  have hfi : Integrable (fun x : ℝ => 1 - x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun x : ℝ => 1 - x) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
    exact sub_nonneg.mpr hx.2.le
  have h_int : (∫ x in (0 : ℝ)..1, (1 - x)) = 1 / 2 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hid : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hconst hid, intervalIntegral.integral_const, integral_id]
    norm_num
  have h_int_Ioo : (∫ x in Set.Ioo (0 : ℝ) 1, (1 - x)) = 1 / 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact h_int
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi h_nonneg, h_int_Ioo]

theorem volume_inOpenTriangle_eq_triArea {a b c : ℝ × ℝ}
    (ha : a ∈ unitSq) (hb : b ∈ unitSq) (hc : c ∈ unitSq) (hne : orient a b c ≠ 0) :
    unitSqMeasure.real {d : ℝ × ℝ | InOpenTriangle d a b c} = triArea a b c := by
  let S : Set (ℝ × ℝ) := {d : ℝ × ℝ | InOpenTriangle d a b c}
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![b.1 - a.1, c.1 - a.1; b.2 - a.2, c.2 - a.2]
  have hL (p : ℝ × ℝ) :
      L p = (p.1 * (b.1 - a.1) + p.2 * (c.1 - a.1),
        p.1 * (b.2 - a.2) + p.2 * (c.2 - a.2)) := by
    simp [L, Matrix.toLin_finTwoProd_apply, mul_comm]
  have hdet : LinearMap.det L = orient a b c := by
    simp [L, LinearMap.det_toLin, Matrix.det_fin_two_of, orient]
    ring
  have hS_eq : S = (fun p : ℝ × ℝ => a + L p) '' T := by
    ext d
    constructor
    · intro hd
      rcases (inOpenTriangle_iff_barycentric (a := a) (b := b) (c := c) (d := d) hne).1 hd with
        ⟨u, v, hu, hv, huv, hd_eq⟩
      refine ⟨(u, v), ?_, ?_⟩
      · exact ⟨hu, hv, huv⟩
      · rw [hd_eq]
        ext <;> simp [hL] <;> ring
    · rintro ⟨p, hp, rfl⟩
      apply (inOpenTriangle_iff_barycentric (a := a) (b := b) (c := c)
        (d := a + L p) hne).2
      refine ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2, ?_⟩
      ext <;> simp [hL] <;> ring
  have hsub : S ⊆ unitSq := inOpenTriangle_subset_unitSq ha hb hc hne
  have hrestr : unitSqMeasure.real S = volume.real S := by
    unfold unitSqMeasure
    have hunitSq : MeasurableSet unitSq := measurableSet_Icc.prod measurableSet_Icc
    rw [measureReal_restrict_apply' hunitSq]
    rw [Set.inter_eq_left.mpr hsub]
  have htrans (U : Set (ℝ × ℝ)) : volume ((fun x => a + x) '' U) = volume U := by
    have h := MeasureTheory.measure_preimage_add (μ := volume) a ((fun x => a + x) '' U)
    rw [Set.preimage_image_eq U (add_right_injective a)] at h
    exact h.symm
  have himage : (fun p : ℝ × ℝ => a + L p) '' T = (fun x => a + x) '' (L '' T) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨L p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hvolS : volume S = ENNReal.ofReal (triArea a b c) := by
    rw [hS_eq, himage, htrans, MeasureTheory.Measure.addHaar_image_linearMap volume L T,
      hdet, volume_openSimplex2, ← ENNReal.ofReal_mul (abs_nonneg (orient a b c))]
    congr 1
    simp [triArea]
    ring
  calc
    unitSqMeasure.real S = volume.real S := hrestr
    _ = (ENNReal.ofReal (triArea a b c)).toReal := by
      change (volume S).toReal = _
      rw [hvolS]
    _ = triArea a b c := ENNReal.toReal_ofReal (by dsimp [triArea]; positivity)

theorem unitSqMeasure4_real_eq_integral_fiber
    (E : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (hE : MeasurableSet E) :
    unitSqMeasure4.real E =
      ∫ p, unitSqMeasure.real {d : ℝ × ℝ | (p.1, p.2.1, p.2.2, d) ∈ E} ∂unitSqMeasure3 := by
  let e : (((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) ≃ᵐ
      ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodAssoc)
  letI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  letI : IsProbabilityMeasure unitSqMeasure3 := by
    unfold unitSqMeasure3
    infer_instance
  letI : IsProbabilityMeasure unitSqMeasure4 := by
    unfold unitSqMeasure4
    infer_instance
  have h₁ : MeasurePreserving MeasurableEquiv.prodAssoc
      ((unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure)).prod unitSqMeasure)
      (unitSqMeasure.prod ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure)) :=
    measurePreserving_prodAssoc _ _ _
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × ℝ))
        MeasurableEquiv.prodAssoc)
      (unitSqMeasure.prod ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure))
      (unitSqMeasure.prod (unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure))) := by
    exact (MeasurePreserving.id unitSqMeasure).prod
      (measurePreserving_prodAssoc unitSqMeasure unitSqMeasure unitSqMeasure)
  have h_e : MeasurePreserving e (unitSqMeasure3.prod unitSqMeasure) unitSqMeasure4 := by
    exact h₁.trans h₂
  have hpre : MeasurableSet (e ⁻¹' E) := hE.preimage h_e.measurable
  have h_int : Integrable ((e ⁻¹' E).indicator (fun _ => (1 : ℝ)))
      (unitSqMeasure3.prod unitSqMeasure) :=
    (integrable_const (1 : ℝ)).indicator hpre
  rw [← h_e.measureReal_preimage hE.nullMeasurableSet,
    ← integral_indicator_one hpre]
  change (∫ z, (e ⁻¹' E).indicator (fun _ => (1 : ℝ)) z
      ∂unitSqMeasure3.prod unitSqMeasure) = _
  rw [integral_prod _ h_int]
  apply integral_congr_ae
  filter_upwards with p
  have hmap : Measurable (fun d : ℝ × ℝ => (p.1, p.2.1, p.2.2, d)) := by
    fun_prop
  change (∫ y, (e ⁻¹' E).indicator (fun _ => (1 : ℝ)) (p, y) ∂unitSqMeasure) = _
  rw [show {d : ℝ × ℝ | (p.1, p.2.1, p.2.2, d) ∈ E} =
      (fun d : ℝ × ℝ => (p.1, p.2.1, p.2.2, d)) ⁻¹' E from rfl]
  rw [← integral_indicator_one (hE.preimage hmap)]
  apply integral_congr_ae
  filter_upwards with d
  rfl

theorem prob_inOpenTriangle_eq_11_144 :
    unitSqMeasure4.real {q | InOpenTriangle q.2.2.2 q.1 q.2.1 q.2.2.1} = 11 / 144 := by
  have hE : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) |
      InOpenTriangle q.2.2.2 q.1 q.2.1 q.2.2.1} := by
    have h₁ : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        orient q.1 q.2.1 q.2.2.2 * orient q.1 q.2.1 q.2.2.1) := by
      unfold orient
      fun_prop
    have h₂ : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        orient q.2.1 q.2.2.1 q.2.2.2 * orient q.2.1 q.2.2.1 q.1) := by
      unfold orient
      fun_prop
    have h₃ : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
        orient q.2.2.1 q.1 q.2.2.2 * orient q.2.2.1 q.1 q.2.1) := by
      unfold orient
      fun_prop
    unfold InOpenTriangle
    simp only [Set.setOf_and]
    exact MeasurableSet.inter (measurableSet_lt measurable_const h₁)
      (MeasurableSet.inter (measurableSet_lt measurable_const h₂)
        (measurableSet_lt measurable_const h₃))
  rw [unitSqMeasure4_real_eq_integral_fiber
    {q | InOpenTriangle q.2.2.2 q.1 q.2.1 q.2.2.1} hE]
  have hunit : MeasurableSet unitSq := by
    unfold unitSq
    exact MeasurableSet.prod measurableSet_Icc measurableSet_Icc
  have hS : MeasurableSet (unitSq ×ˢ (unitSq ×ˢ unitSq) :
      Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) :=
    hunit.prod (hunit.prod hunit)
  have hmeasure : unitSqMeasure3 =
      (volume.prod (volume.prod volume)).restrict (unitSq ×ˢ (unitSq ×ˢ unitSq)) := by
    unfold unitSqMeasure3 unitSqMeasure
    rw [Measure.prod_restrict, Measure.prod_restrict]
  have hmemS : ∀ᵐ p ∂unitSqMeasure3, p ∈ (unitSq ×ˢ (unitSq ×ˢ unitSq) :
      Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) := by
    rw [hmeasure]
    exact ae_restrict_mem hS
  have horient : ∀ᵐ p ∂unitSqMeasure3, orient p.1 p.2.1 p.2.2 ≠ 0 := by
    have hz := (MeasureTheory.measure_eq_zero_iff_ae_notMem).mp collinear_measure_zero
    simpa only [Set.mem_setOf_eq, not_not] using hz
  have hae : (fun p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      unitSqMeasure.real {d : ℝ × ℝ |
        (p.1, p.2.1, p.2.2, d) ∈ {q | InOpenTriangle q.2.2.2 q.1 q.2.1 q.2.2.1}}) =ᵐ[unitSqMeasure3]
      (fun p => triArea p.1 p.2.1 p.2.2) := by
    filter_upwards [hmemS, horient] with p hp hpo
    have hval := volume_inOpenTriangle_eq_triArea hp.1 hp.2.1 hp.2.2 hpo
    simpa using hval
  rw [integral_congr_ae hae]
  exact expected_triArea_unitSq

theorem measurePreserving_unitSqMeasure4_swaps :
    MeasurePreserving (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (q.2.1, q.1, q.2.2.1, q.2.2.2))
      unitSqMeasure4 unitSqMeasure4 ∧
    MeasurePreserving (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.2.1, q.2.1, q.2.2.2))
      unitSqMeasure4 unitSqMeasure4 ∧
    MeasurePreserving (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (q.1, q.2.1, q.2.2.2, q.2.2.1))
      unitSqMeasure4 unitSqMeasure4 := by
  letI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  letI : IsProbabilityMeasure unitSqMeasure3 := by
    unfold unitSqMeasure3
    infer_instance
  have h12_assoc :
      MeasurePreserving
        (MeasurableEquiv.prodAssoc :
          ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ
            (ℝ × ℝ) × (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)))
        ((unitSqMeasure.prod unitSqMeasure).prod (unitSqMeasure.prod unitSqMeasure))
        (unitSqMeasure.prod (unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure))) :=
    measurePreserving_prodAssoc unitSqMeasure unitSqMeasure (unitSqMeasure.prod unitSqMeasure)
  have h12_swap :
      MeasurePreserving
        (Prod.map Prod.swap id :
          ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) →
            ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))
        ((unitSqMeasure.prod unitSqMeasure).prod (unitSqMeasure.prod unitSqMeasure))
        ((unitSqMeasure.prod unitSqMeasure).prod (unitSqMeasure.prod unitSqMeasure)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id (unitSqMeasure.prod unitSqMeasure))
  have h12' :
      MeasurePreserving
        (MeasurableEquiv.prodAssoc ∘ (Prod.map Prod.swap id) ∘
          MeasurableEquiv.prodAssoc.symm)
        unitSqMeasure4 unitSqMeasure4 :=
    h12_assoc.comp (h12_swap.comp h12_assoc.symm)
  have h23_assoc :
      MeasurePreserving
        (MeasurableEquiv.prodAssoc :
          ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ≃ᵐ
            (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
        ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure)
        (unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure)) :=
    measurePreserving_prodAssoc unitSqMeasure unitSqMeasure unitSqMeasure
  have h23_swap :
      MeasurePreserving
        (Prod.map Prod.swap id :
          ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) →
            ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ))
        ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure)
        ((unitSqMeasure.prod unitSqMeasure).prod unitSqMeasure) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id unitSqMeasure)
  have h23_3 :
      MeasurePreserving
        (MeasurableEquiv.prodAssoc ∘ (Prod.map Prod.swap id) ∘
          MeasurableEquiv.prodAssoc.symm)
        (unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure))
        (unitSqMeasure.prod (unitSqMeasure.prod unitSqMeasure)) :=
    h23_assoc.comp (h23_swap.comp h23_assoc.symm)
  have h23' :
      MeasurePreserving
        (Prod.map id
          (MeasurableEquiv.prodAssoc ∘ (Prod.map Prod.swap id) ∘
            MeasurableEquiv.prodAssoc.symm))
        unitSqMeasure4 unitSqMeasure4 :=
    (MeasurePreserving.id unitSqMeasure).prod h23_3
  have h34' :
      MeasurePreserving
        (Prod.map id (Prod.map id Prod.swap))
        unitSqMeasure4 unitSqMeasure4 :=
    (MeasurePreserving.id unitSqMeasure).prod
      ((MeasurePreserving.id unitSqMeasure).prod Measure.measurePreserving_swap)
  have h12_fun :
      (MeasurableEquiv.prodAssoc ∘ (Prod.map Prod.swap id) ∘
          MeasurableEquiv.prodAssoc.symm) =
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          (q.2.1, q.1, q.2.2.1, q.2.2.2)) := by
    funext q
    rfl
  have h23_fun :
      (Prod.map id
          (MeasurableEquiv.prodAssoc ∘ (Prod.map Prod.swap id) ∘
            MeasurableEquiv.prodAssoc.symm)) =
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          (q.1, q.2.2.1, q.2.1, q.2.2.2)) := by
    funext q
    rfl
  have h34_fun :
      (Prod.map id (Prod.map id Prod.swap)) =
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
          (q.1, q.2.1, q.2.2.2, q.2.2.1)) := by
    funext q
    rfl
  rw [h12_fun] at h12'
  rw [h23_fun] at h23'
  rw [h34_fun] at h34'
  exact ⟨h12', h23', h34'⟩

theorem generalPosition_ae_unitSqMeasure4 :
    ∀ᵐ q ∂unitSqMeasure4, GeneralPosition q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  letI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  haveI : IsProbabilityMeasure unitSqMeasure3 := by
    unfold unitSqMeasure3
    infer_instance
  rcases measurePreserving_unitSqMeasure4_swaps with ⟨hswap₁, hswap₂, hswap₃⟩
  have hsnd : MeasurePreserving
      (Prod.snd : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
        ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      unitSqMeasure4 unitSqMeasure3 := measurePreserving_snd
  have hz (f : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (hf : MeasurePreserving f unitSqMeasure4 unitSqMeasure3) :
      unitSqMeasure4 {q | orient (f q).1 (f q).2.1 (f q).2.2 = 0} = 0 := by
    have hle := hf.measure_preimage_le
      {p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) | orient p.1 p.2.1 p.2.2 = 0}
    rw [collinear_measure_zero] at hle
    exact le_antisymm hle bot_le
  have h₁ : unitSqMeasure4 {q | orient q.1 q.2.1 q.2.2.1 = 0} = 0 := by
    simpa [Function.comp_def] using hz _ (hsnd.comp (hswap₁.comp (hswap₂.comp hswap₃)))
  have h₂ : unitSqMeasure4 {q | orient q.1 q.2.1 q.2.2.2 = 0} = 0 := by
    simpa [Function.comp_def] using hz _ (hsnd.comp (hswap₁.comp hswap₂))
  have h₃ : unitSqMeasure4 {q | orient q.1 q.2.2.1 q.2.2.2 = 0} = 0 := by
    simpa [Function.comp_def] using hz _ (hsnd.comp hswap₁)
  have h₄ : unitSqMeasure4 {q | orient q.2.1 q.2.2.1 q.2.2.2 = 0} = 0 := by
    simpa [Function.comp_def] using hz _ hsnd
  have hae₁ : ∀ᵐ q ∂unitSqMeasure4, orient q.1 q.2.1 q.2.2.1 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h₁
  have hae₂ : ∀ᵐ q ∂unitSqMeasure4, orient q.1 q.2.1 q.2.2.2 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h₂
  have hae₃ : ∀ᵐ q ∂unitSqMeasure4, orient q.1 q.2.2.1 q.2.2.2 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h₃
  have hae₄ : ∀ᵐ q ∂unitSqMeasure4, orient q.2.1 q.2.2.1 q.2.2.2 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h₄
  filter_upwards [hae₁, hae₂, hae₃, hae₄] with q hq₁ hq₂ hq₃ hq₄
  exact ⟨hq₁, hq₂, hq₃, hq₄⟩

theorem prob_segsCross_unitSq :
    unitSqMeasure4.real {q | SegsCross q.1 q.2.1 q.2.2.1 q.2.2.2} = 25 / 108 := by
  classical
  let μ : Measure ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := unitSqMeasure4
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | SegsCross q.1 q.2.1 q.2.2.1 q.2.2.2}
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | SegsCross q.1 q.2.2.1 q.2.1 q.2.2.2}
  let C : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | SegsCross q.1 q.2.2.2 q.2.1 q.2.2.1}
  let D : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | InOpenTriangle q.2.2.2 q.1 q.2.1 q.2.2.1}
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | InOpenTriangle q.2.2.1 q.1 q.2.1 q.2.2.2}
  let F : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | InOpenTriangle q.2.1 q.1 q.2.2.1 q.2.2.2}
  let G : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | InOpenTriangle q.1 q.2.1 q.2.2.1 q.2.2.2}
  haveI : IsProbabilityMeasure unitSqMeasure := isProbabilityMeasure_unitSqMeasure
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ, unitSqMeasure4, unitSqMeasure3]
    infer_instance
  change μ.real A = 25 / 108
  have hcont_orient (f g h : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ)
      (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
      Continuous (fun q => orient (f q) (g q) (h q)) := by
    exact ((hg.fst.sub hf.fst).mul (hh.snd.sub hf.snd)).sub
      ((hg.snd.sub hf.snd).mul (hh.fst.sub hf.fst))
  have hopen_cross (f g h i : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ)
      (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hi : Continuous i) :
      IsOpen {q | SegsCross (f q) (g q) (h q) (i q)} := by
    have h1 : IsOpen {q | orient (f q) (g q) (h q) * orient (f q) (g q) (i q) < 0} :=
      isOpen_lt ((hcont_orient f g h hf hg hh).mul
        (hcont_orient f g i hf hg hi)) continuous_const
    have h2 : IsOpen {q | orient (h q) (i q) (f q) * orient (h q) (i q) (g q) < 0} :=
      isOpen_lt ((hcont_orient h i f hh hi hf).mul
        (hcont_orient h i g hh hi hg)) continuous_const
    rw [show {q | SegsCross (f q) (g q) (h q) (i q)} =
      {q | orient (f q) (g q) (h q) * orient (f q) (g q) (i q) < 0} ∩
      {q | orient (h q) (i q) (f q) * orient (h q) (i q) (g q) < 0} by
        ext q
        rfl]
    exact h1.inter h2
  have hopen_triangle (d a b c : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ)
      (hd : Continuous d) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
      IsOpen {q | InOpenTriangle (d q) (a q) (b q) (c q)} := by
    have h1 : IsOpen {q | 0 < orient (a q) (b q) (d q) * orient (a q) (b q) (c q)} :=
      isOpen_lt continuous_const ((hcont_orient a b d ha hb hd).mul
        (hcont_orient a b c ha hb hc))
    have h2 : IsOpen {q | 0 < orient (b q) (c q) (d q) * orient (b q) (c q) (a q)} :=
      isOpen_lt continuous_const ((hcont_orient b c d hb hc hd).mul
        (hcont_orient b c a hb hc ha))
    have h3 : IsOpen {q | 0 < orient (c q) (a q) (d q) * orient (c q) (a q) (b q)} :=
      isOpen_lt continuous_const ((hcont_orient c a d hc ha hd).mul
        (hcont_orient c a b hc ha hb))
    rw [show {q | InOpenTriangle (d q) (a q) (b q) (c q)} =
      {q | 0 < orient (a q) (b q) (d q) * orient (a q) (b q) (c q)} ∩
      ({q | 0 < orient (b q) (c q) (d q) * orient (b q) (c q) (a q)} ∩
       {q | 0 < orient (c q) (a q) (d q) * orient (c q) (a q) (b q)}) by
        ext q
        rfl]
    exact h1.inter (h2.inter h3)
  have hqa : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => q.1) := by
    fun_prop
  have hqb : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => q.2.1) := by
    fun_prop
  have hqc : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => q.2.2.1) := by
    fun_prop
  have hqd : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => q.2.2.2) := by
    fun_prop
  have hA : MeasurableSet A := by
    apply IsOpen.measurableSet
    simpa [A] using hopen_cross (fun q => q.1) (fun q => q.2.1)
      (fun q => q.2.2.1) (fun q => q.2.2.2) hqa hqb hqc hqd
  have hB : MeasurableSet B := by
    apply IsOpen.measurableSet
    simpa [B] using hopen_cross (fun q => q.1) (fun q => q.2.2.1)
      (fun q => q.2.1) (fun q => q.2.2.2) hqa hqc hqb hqd
  have hC : MeasurableSet C := by
    apply IsOpen.measurableSet
    simpa [C] using hopen_cross (fun q => q.1) (fun q => q.2.2.2)
      (fun q => q.2.1) (fun q => q.2.2.1) hqa hqd hqb hqc
  have hD : MeasurableSet D := by
    apply IsOpen.measurableSet
    simpa [D] using hopen_triangle (fun q => q.2.2.2) (fun q => q.1)
      (fun q => q.2.1) (fun q => q.2.2.1) hqd hqa hqb hqc
  have hE : MeasurableSet E := by
    apply IsOpen.measurableSet
    simpa [E] using hopen_triangle (fun q => q.2.2.1) (fun q => q.1)
      (fun q => q.2.1) (fun q => q.2.2.2) hqc hqa hqb hqd
  have hF : MeasurableSet F := by
    apply IsOpen.measurableSet
    simpa [F] using hopen_triangle (fun q => q.2.1) (fun q => q.1)
      (fun q => q.2.2.1) (fun q => q.2.2.2) hqb hqa hqc hqd
  have hG : MeasurableSet G := by
    apply IsOpen.measurableSet
    simpa [G] using hopen_triangle (fun q => q.1) (fun q => q.2.1)
      (fun q => q.2.2.1) (fun q => q.2.2.2) hqa hqb hqc hqd
  rcases measurePreserving_unitSqMeasure4_swaps with ⟨hswap_ab, hswap_bc, hswap_cd⟩
  have hreal_preimage {f : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))} (hf : MeasurePreserving f μ μ)
      {S T : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))}
      (hS : MeasurableSet S) (hST : f ⁻¹' S = T) :
      μ.real T = μ.real S := by
    rw [← hST]
    exact congrArg ENNReal.toReal (hf.measure_preimage hS.nullMeasurableSet)
  have hBval : μ.real B = μ.real A := by
    apply hreal_preimage hswap_bc hA
    ext q
    simp [A, B, Set.preimage]
  have hCval : μ.real C = μ.real A := by
    apply hreal_preimage (hswap_bc.comp hswap_cd) hA
    ext q
    simp [A, C, Set.preimage, Function.comp_def]
  have hDval : μ.real D = 11 / 144 := by
    simpa [μ, D] using prob_inOpenTriangle_eq_11_144
  have hEval : μ.real E = 11 / 144 := by
    rw [← hDval]
    apply hreal_preimage hswap_cd hD
    ext q
    simp [D, E, Set.preimage]
  have hFval : μ.real F = 11 / 144 := by
    rw [← hDval]
    apply hreal_preimage (hswap_cd.comp hswap_bc) hD
    ext q
    simp [D, F, Set.preimage, Function.comp_def]
  have hGval : μ.real G = 11 / 144 := by
    rw [← hDval]
    apply hreal_preimage (hswap_cd.comp (hswap_bc.comp hswap_ab)) hD
    ext q
    simp [D, G, Set.preimage, Function.comp_def]
  have hpoint : ∀ᵐ q ∂μ,
      (if q ∈ A then (1 : ℝ) else 0) +
      (if q ∈ B then (1 : ℝ) else 0) +
      (if q ∈ C then (1 : ℝ) else 0) +
      (if q ∈ D then (1 : ℝ) else 0) +
      (if q ∈ E then (1 : ℝ) else 0) +
      (if q ∈ F then (1 : ℝ) else 0) +
      (if q ∈ G then (1 : ℝ) else 0) = 1 := by
    have hae : ∀ᵐ q ∂μ, GeneralPosition q.1 q.2.1 q.2.2.1 q.2.2.2 :=
      generalPosition_ae_unitSqMeasure4
    filter_upwards [hae] with q hq
    simpa [A, B, C, D, E, F, G] using generalPosition_seven_way_partition hq
  have hintegral :
      (∫ q, ((if q ∈ A then (1 : ℝ) else 0) +
      (if q ∈ B then (1 : ℝ) else 0) +
      (if q ∈ C then (1 : ℝ) else 0) +
      (if q ∈ D then (1 : ℝ) else 0) +
      (if q ∈ E then (1 : ℝ) else 0) +
      (if q ∈ F then (1 : ℝ) else 0) +
      (if q ∈ G then (1 : ℝ) else 0)) ∂μ) = 1 := by
    calc
      _ = ∫ _q, (1 : ℝ) ∂μ := integral_congr_ae hpoint
      _ = 1 := by simp
  have hI (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (hS : MeasurableSet S) :
      Integrable (fun q => if q ∈ S then (1 : ℝ) else 0) μ := by
    change Integrable (S.indicator (fun _ => (1 : ℝ))) μ
    exact (MeasureTheory.integrable_const (μ := μ) (1 : ℝ)).indicator hS
  have hInt (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (hS : MeasurableSet S) :
      (∫ q, (if q ∈ S then (1 : ℝ) else 0) ∂μ) = μ.real S := by
    change (∫ q, S.indicator (fun _ => (1 : ℝ)) q ∂μ) = μ.real S
    exact MeasureTheory.integral_indicator_one hS
  have hIadd {f g : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
      (hf : Integrable f μ) (hg : Integrable g μ) :
      Integrable (fun q => f q + g q) μ := hf.add hg
  have hI1 := hI A hA
  have hI2 := hI B hB
  have hI3 := hI C hC
  have hI4 := hI D hD
  have hI5 := hI E hE
  have hI6 := hI F hF
  have hI7 := hI G hG
  have hI12 := hIadd hI1 hI2
  have hI123 := hIadd hI12 hI3
  have hI1234 := hIadd hI123 hI4
  have hI12345 := hIadd hI1234 hI5
  have hI123456 := hIadd hI12345 hI6
  simp only [integral_add, hI1, hI2, hI3, hI4, hI5, hI6, hI7,
    hI12, hI123, hI1234, hI12345, hI123456] at hintegral
  rw [hInt A hA, hInt B hB, hInt C hC, hInt D hD, hInt E hE, hInt F hF,
    hInt G hG, hBval, hCval, hDval, hEval, hFval, hGval] at hintegral
  linarith

theorem congestion_expected_crossings_25_108 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ) (E : Finset (Fin N) → Set Ω)
    (hE : ∀ s, MeasurableSet (E s))
    (hp : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 2,
      μ.real (E s) = unitSqMeasure4.real {q | SegsCross q.1 q.2.1 q.2.2.1 q.2.2.2}) :
    (∫ ω, ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard 2, (E s).indicator 1 ω ∂μ) =
      (N.choose 2 : ℝ) * (25 / 108) ∧
    Tendsto (fun n : ℕ => (n.choose 2 : ℝ) * (25 / 108) / (n : ℝ) ^ 2) atTop (𝓝 (25 / 216)) := by
  constructor
  · apply Congestion.expected_count μ N E hE (25 / 108)
    intro s hs
    rw [hp s hs, prob_segsCross_unitSq]
  · convert Congestion.quadratic_scaling (25 / 108) using 1 <;> norm_num

theorem disk_boundary_cos_ge {R r θ φ : ℝ} (hR : 1 < R) (hr : 0 < r)
    (hcov : (R * Real.cos θ - r * Real.cos φ) ^ 2 + (R * Real.sin θ - r * Real.sin φ) ^ 2 ≤ 1) :
    Real.sqrt (R ^ 2 - 1) / R ≤ Real.cos (θ - φ) := by
  have hRpos : 0 < R := by linarith
  have hsqrt_sq : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hcosθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcosφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hexpand :
      (R * Real.cos θ - r * Real.cos φ) ^ 2 +
          (R * Real.sin θ - r * Real.sin φ) ^ 2 =
        R ^ 2 + r ^ 2 - 2 * R * r * Real.cos (θ - φ) := by
    calc
      _ = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
          2 * R * r * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by
            ring
      _ = _ := by rw [hcosθ, hcosφ, Real.cos_sub]; ring
  rw [hexpand] at hcov
  have h1 : r ^ 2 + (R ^ 2 - 1) ≤ 2 * R * r * Real.cos (θ - φ) := by
    nlinarith
  have hamgm : 2 * r * Real.sqrt (R ^ 2 - 1) ≤ r ^ 2 + (R ^ 2 - 1) := by
    nlinarith [sq_nonneg (r - Real.sqrt (R ^ 2 - 1))]
  have h2 : 2 * r * Real.sqrt (R ^ 2 - 1) ≤ 2 * R * r * Real.cos (θ - φ) :=
    le_trans hamgm h1
  have h2' : 2 * r * Real.sqrt (R ^ 2 - 1) ≤
      (2 * r) * (R * Real.cos (θ - φ)) := by
    calc
      _ ≤ 2 * R * r * Real.cos (θ - φ) := h2
      _ = (2 * r) * (R * Real.cos (θ - φ)) := by ring
  have h3 : Real.sqrt (R ^ 2 - 1) ≤ R * Real.cos (θ - φ) :=
    le_of_mul_le_mul_left h2' (by positivity)
  rw [div_le_iff₀ hRpos]
  nlinarith

theorem arccos_sqrt_lt_pi_div {k : ℕ} (hk : 3 ≤ k) {R : ℝ}
    (hR : 1 / Real.sin (Real.pi / (k : ℝ)) < R) :
    Real.arccos (Real.sqrt (R ^ 2 - 1) / R) < Real.pi / (k : ℝ) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpk_pos : 0 < Real.pi / (k : ℝ) := div_pos hpi hkpos
  have hpk_le : Real.pi / (k : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left hpi.le (by norm_num) hkR
  have hpk_lt_pi : Real.pi / (k : ℝ) < Real.pi := by
    calc
      Real.pi / (k : ℝ) ≤ Real.pi / 3 := hpk_le
      _ < Real.pi := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hpk_pos hpk_lt_pi
  have hge : (1 : ℝ) ≤ 1 / Real.sin (Real.pi / (k : ℝ)) :=
    (le_div_iff₀ hsin_pos).2 (by simpa using (Real.sin_le_one (x := Real.pi / (k : ℝ))))
  have hR1 : 1 < R := lt_of_le_of_lt hge hR
  have hRpos : 0 < R := by linarith
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hs : (Real.sqrt (R ^ 2 - 1)) ^ 2 = R ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hsq : 1 - (Real.sqrt (R ^ 2 - 1) / R) ^ 2 = (1 / R) ^ 2 := by
    rw [div_pow, hs]
    field_simp
    <;> ring
  have hsin : Real.sin (Real.arccos (Real.sqrt (R ^ 2 - 1) / R)) = 1 / R := by
    rw [Real.sin_arccos, hsq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / R)]
  have ha0 : 0 ≤ Real.arccos (Real.sqrt (R ^ 2 - 1) / R) := Real.arccos_nonneg _
  have ha_le : Real.arccos (Real.sqrt (R ^ 2 - 1) / R) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (div_nonneg (Real.sqrt_nonneg _) hRpos.le)
  have hb_le : Real.pi / (k : ℝ) ≤ Real.pi / 2 := by linarith
  have ha_mem : Real.arccos (Real.sqrt (R ^ 2 - 1) / R) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, ha_le⟩
  have hb_mem : Real.pi / (k : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, hb_le⟩
  apply (Real.strictMonoOn_sin.lt_iff_lt ha_mem hb_mem).mp
  rw [hsin]
  exact (div_lt_iff₀ hRpos).2 (by
    simpa [mul_comm] using (div_lt_iff₀ hsin_pos).1 hR)

theorem card_int_in_Icc_le {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ (b - a) + 1 := by
  by_cases h : ⌈a⌉ ≤ ⌊b⌋
  · rw [Int.card_Icc]
    have hnonneg : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    have hcast_int : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ :=
      Int.toNat_of_nonneg hnonneg
    have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) =
        (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      exact_mod_cast hcast_int
    rw [hcast]
    have ha : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
    have hb : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    linarith
  · have hempty : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ :=
      Finset.Icc_eq_empty_of_lt (lt_of_not_ge h)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    linarith

theorem exists_int_abs_sub_two_pi_le {α δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ < Real.pi)
    (hcos : Real.cos δ ≤ Real.cos α) :
    ∃ k : ℤ, |α - 2 * Real.pi * (k : ℝ)| ≤ δ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have h2π : 0 < 2 * Real.pi := by positivity
  let k : ℤ := round (α / (2 * Real.pi))
  let β : ℝ := α - 2 * Real.pi * (k : ℝ)
  have hround : |α / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 := by
    dsimp [k]
    exact abs_sub_round _
  have hβ_eq : β = (2 * Real.pi) * (α / (2 * Real.pi) - (k : ℝ)) := by
    dsimp [β]
    field_simp
    <;> ring
  have hβ_abs : |β| = (2 * Real.pi) * |α / (2 * Real.pi) - (k : ℝ)| := by
    rw [hβ_eq, abs_mul, abs_of_pos h2π]
  have hβpi : |β| ≤ Real.pi := by
    rw [hβ_abs]
    have h := mul_le_mul_of_nonneg_left hround (le_of_lt h2π)
    nlinarith
  have hβmem : |β| ∈ Set.Icc (0 : ℝ) Real.pi := ⟨abs_nonneg β, hβpi⟩
  have hδmem : δ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hδ0, hδpi.le⟩
  have hcosβ : Real.cos β = Real.cos α := by
    dsimp [β]
    have h := Real.cos_sub_int_mul_two_pi α k
    convert h using 1 <;> ring
  have hcosabs : Real.cos |β| = Real.cos α := by
    rw [Real.cos_abs, hcosβ]
  have hcos' : Real.cos δ ≤ Real.cos |β| := by rwa [hcosabs]
  refine ⟨k, ?_⟩
  change |β| ≤ δ
  by_contra h
  have hlt : δ < |β| := lt_of_not_ge h
  have hanti := Real.strictAntiOn_cos hδmem hβmem hlt
  linarith

theorem boundary_points_covered_by_one_disk_le {R : ℝ} (hR : 1 < R) {M : ℕ} (hM : 0 < M)
    (c : ℝ × ℝ) :
    ((Finset.univ.filter fun j : Fin M =>
        (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.1) ^ 2 +
        (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.2) ^ 2 ≤ 1).card : ℝ) ≤
      (M : ℝ) * (Real.arccos (Real.sqrt (R ^ 2 - 1) / R) / Real.pi) + 1 := by
  classical
  let δ : ℝ := Real.arccos (Real.sqrt (R ^ 2 - 1) / R)
  have hR0 : 0 < R := by linarith
  have hratio0 : 0 ≤ Real.sqrt (R ^ 2 - 1) / R :=
    div_nonneg (Real.sqrt_nonneg _) hR0.le
  have hratio1 : Real.sqrt (R ^ 2 - 1) / R ≤ 1 := by
    apply (div_le_one hR0).2
    apply (Real.sqrt_le_left hR0.le).2
    nlinarith
  have hδ0 : 0 ≤ δ := Real.arccos_nonneg _
  have hδπ : δ < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcosδ : Real.cos δ = Real.sqrt (R ^ 2 - 1) / R :=
    Real.cos_arccos (by linarith) hratio1
  let P : Fin M → Prop := fun j =>
    (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.1) ^ 2 +
    (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.2) ^ 2 ≤ 1
  let S : Finset (Fin M) := Finset.univ.filter P
  change (S.card : ℝ) ≤ (M : ℝ) * (δ / Real.pi) + 1
  by_cases hc : c = (0, 0)
  · have hc1 : c.1 = 0 := by simp [hc]
    have hc2 : c.2 = 0 := by simp [hc]
    have hempty : S = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j _ hjP
      have hj : (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.1) ^ 2 +
          (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.2) ^ 2 ≤ 1 := by
        simpa [P] using hjP
      rw [hc1, hc2] at hj
      have heq : (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - 0) ^ 2 +
          (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - 0) ^ 2 = R ^ 2 := by
        calc
          _ = R ^ 2 * (Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) ^ 2 +
              Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) ^ 2) := by ring
          _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [heq] at hj
      have hR2 : 1 < R ^ 2 := by nlinarith
      linarith
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · let z : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I
    have hz : z ≠ 0 := by
      intro hz0
      have hre := congrArg Complex.re hz0
      have him := congrArg Complex.im hz0
      simp [z] at hre him
      apply hc
      ext <;> simp_all
    let r : ℝ := ‖z‖
    let φ : ℝ := Complex.arg z
    have hr : 0 < r := norm_pos_iff.mpr hz
    have hrcos : r * Real.cos φ = c.1 := by
      simpa [r, φ, z] using Complex.norm_mul_cos_arg z
    have hrsin : r * Real.sin φ = c.2 := by
      simpa [r, φ, z] using Complex.norm_mul_sin_arg z
    have hex (j : Fin M) (hj : P j) :
        ∃ k : ℤ, |2 * Real.pi * (j.val : ℝ) / (M : ℝ) - φ -
          2 * Real.pi * (k : ℝ)| ≤ δ := by
      have hj' : (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.1) ^ 2 +
          (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - c.2) ^ 2 ≤ 1 := by
        simpa [P] using hj
      have hcov : (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) -
            r * Real.cos φ) ^ 2 +
          (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) -
            r * Real.sin φ) ^ 2 ≤ 1 := by
        simpa only [hrcos, hrsin] using hj'
      have hcos := disk_boundary_cos_ge (R := R) (r := r)
        (θ := 2 * Real.pi * (j.val : ℝ) / (M : ℝ)) (φ := φ) hR hr hcov
      apply exists_int_abs_sub_two_pi_le hδ0 hδπ
      rw [hcosδ]
      exact hcos
    let kf : Fin M → ℤ := fun j => if hj : P j then Classical.choose (hex j hj) else 0
    have hkf (j : Fin M) (hj : P j) :
        |2 * Real.pi * (j.val : ℝ) / (M : ℝ) - φ -
          2 * Real.pi * (kf j : ℝ)| ≤ δ := by
      simp only [kf, dif_pos hj]
      exact Classical.choose_spec (hex j hj)
    let zf : Fin M → ℤ := fun j => (j.val : ℤ) - (M : ℤ) * kf j
    let a : ℝ := (M : ℝ) * (φ - δ) / (2 * Real.pi)
    let b : ℝ := (M : ℝ) * (φ + δ) / (2 * Real.pi)
    let I : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋
    have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
    have h2π : 0 < 2 * Real.pi := by positivity
    have hz_mem (j : Fin M) (hj : j ∈ S) : zf j ∈ I := by
      have hjP : P j := by
        have hj' : j ∈ Finset.univ.filter P := by simpa [S] using hj
        exact (Finset.mem_filter.mp hj').2
      have hα := hkf j hjP
      have hz_eq : 2 * Real.pi * (zf j : ℝ) / (M : ℝ) - φ =
          2 * Real.pi * (j.val : ℝ) / (M : ℝ) - φ - 2 * Real.pi * (kf j : ℝ) := by
        simp only [zf, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        field_simp
        ring
      have hα' : |2 * Real.pi * (zf j : ℝ) / (M : ℝ) - φ| ≤ δ := by
        rw [hz_eq]
        exact hα
      have hbounds := abs_le.mp hα'
      have h₁ : φ - δ ≤ 2 * Real.pi * (zf j : ℝ) / (M : ℝ) := by
        linarith [hbounds.1]
      have h₂ : 2 * Real.pi * (zf j : ℝ) / (M : ℝ) ≤ φ + δ := by
        linarith [hbounds.2]
      have ha : a ≤ (zf j : ℝ) := by
        dsimp [a]
        apply (div_le_iff₀ h2π).2
        have hmul := (le_div_iff₀ hMreal).1 h₁
        calc
          (M : ℝ) * (φ - δ) = (φ - δ) * (M : ℝ) := by ring
          _ ≤ 2 * Real.pi * (zf j : ℝ) := hmul
          _ = (zf j : ℝ) * (2 * Real.pi) := by ring
      have hb : (zf j : ℝ) ≤ b := by
        dsimp [b]
        apply (le_div_iff₀ h2π).2
        have hmul := (div_le_iff₀ hMreal).1 h₂
        calc
          (zf j : ℝ) * (2 * Real.pi) = 2 * Real.pi * (zf j : ℝ) := by ring
          _ ≤ (φ + δ) * (M : ℝ) := hmul
          _ = (M : ℝ) * (φ + δ) := by ring
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ha, Int.le_floor.mpr hb⟩
    have hzf_inj : Set.InjOn zf (↑S : Set (Fin M)) := by
      intro i _ j _ hij
      have hmod : (i.val : ℤ) % (M : ℤ) = (j.val : ℤ) % (M : ℤ) := by
        have h := congrArg (fun n : ℤ => n % (M : ℤ)) hij
        simpa [zf] using h
      have hi_lt : (i.val : ℤ) < (M : ℤ) := by exact_mod_cast i.isLt
      have hj_lt : (j.val : ℤ) < (M : ℤ) := by exact_mod_cast j.isLt
      have hi0 : 0 ≤ (i.val : ℤ) := by exact_mod_cast Nat.zero_le i.val
      have hj0 : 0 ≤ (j.val : ℤ) := by exact_mod_cast Nat.zero_le j.val
      have hi_mod : (i.val : ℤ) % (M : ℤ) = (i.val : ℤ) := Int.emod_eq_of_lt hi0 hi_lt
      have hj_mod : (j.val : ℤ) % (M : ℤ) = (j.val : ℤ) := Int.emod_eq_of_lt hj0 hj_lt
      have hij_int : (i.val : ℤ) = (j.val : ℤ) := by
        rw [← hi_mod, ← hj_mod, hmod]
      apply Fin.ext
      exact_mod_cast hij_int
    have hcard : S.card ≤ I.card := by
      apply Finset.card_le_card_of_injOn zf _ hzf_inj
      intro j hj
      exact hz_mem j hj
    have hab : a ≤ b := by
      dsimp [a, b]
      have hM0 : 0 ≤ (M : ℝ) := by positivity
      have h : φ - δ ≤ φ + δ := by linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hM0) h2π.le
    have hI : (I.card : ℝ) ≤ b - a + 1 := by
      simpa [I] using card_int_in_Icc_le hab
    have hba : b - a + 1 = (M : ℝ) * (δ / Real.pi) + 1 := by
      dsimp [a, b]
      ring
    calc
      (S.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hcard
      _ ≤ b - a + 1 := hI
      _ = (M : ℝ) * (δ / Real.pi) + 1 := hba

theorem cover_radius_le_inv_sin {k : ℕ} (hk : 3 ≤ k) {R : ℝ} {c : Fin k → ℝ × ℝ}
    (hcov : CoversDisk k R c) :
    R ≤ 1 / Real.sin (Real.pi / (k : ℝ)) := by
  classical
  by_contra h
  have h' : 1 / Real.sin (Real.pi / (k : ℝ)) < R := not_le.1 h
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk1R : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hπ : 0 < Real.pi := Real.pi_pos
  have hαpos : 0 < Real.pi / (k : ℝ) := div_pos hπ hkR
  have hαlt : Real.pi / (k : ℝ) < Real.pi := by
    apply (div_lt_iff₀ hkR).2
    calc
      Real.pi = Real.pi * 1 := by ring
      _ < Real.pi * (k : ℝ) := mul_lt_mul_of_pos_left hk1R hπ
  have hsin : 0 < Real.sin (Real.pi / (k : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hαpos hαlt
  have hone : 1 ≤ 1 / Real.sin (Real.pi / (k : ℝ)) := by
    apply (le_div_iff₀ hsin).2
    simpa using Real.sin_le_one (Real.pi / (k : ℝ))
  have hR : 1 < R := lt_of_le_of_lt hone h'
  let δ : ℝ := Real.arccos (Real.sqrt (R ^ 2 - 1) / R)
  have hδ : δ < Real.pi / (k : ℝ) := by
    dsimp [δ]
    exact arccos_sqrt_lt_pi_div hk h'
  have hδk : δ * (k : ℝ) < Real.pi := (lt_div_iff₀ hkR).1 hδ
  have hkδ' : (k : ℝ) * δ < Real.pi := by
    simpa [mul_comm] using hδk
  have hkδ : (k : ℝ) * (δ / Real.pi) < 1 := by
    calc
      (k : ℝ) * (δ / Real.pi) = ((k : ℝ) * δ) / Real.pi := by ring
      _ < 1 := (div_lt_one hπ).2 hkδ'
  have hA : 0 < 1 - (k : ℝ) * (δ / Real.pi) := sub_pos.2 hkδ
  obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) / (1 - (k : ℝ) * (δ / Real.pi)))
  have hdivpos : 0 < (k : ℝ) / (1 - (k : ℝ) * (δ / Real.pi)) := div_pos hkR hA
  have hMreal : (0 : ℝ) < M := lt_trans hdivpos hM
  have hMpos : 0 < M := by exact_mod_cast hMreal
  have hM' : (k : ℝ) < (M : ℝ) * (1 - (k : ℝ) * (δ / Real.pi)) :=
    (div_lt_iff₀ hA).1 hM
  have hlarge : (k : ℝ) * ((M : ℝ) * (δ / Real.pi) + 1) < M := by
    nlinarith [hM']
  let S : Fin k → Finset (Fin M) := fun i =>
    Finset.univ.filter fun j : Fin M =>
      (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - (c i).1) ^ 2 +
      (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) - (c i).2) ^ 2 ≤ 1
  have hbound (i : Fin k) : ((S i).card : ℝ) ≤ (M : ℝ) * (δ / Real.pi) + 1 := by
    dsimp [S]
    exact boundary_points_covered_by_one_disk_le hR hMpos (c i)
  have hcover : (Finset.univ : Finset (Fin M)) ⊆ Finset.univ.biUnion S := by
    intro j _
    have hboundary :
        (R * Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ))) ^ 2 +
        (R * Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ))) ^ 2 = R ^ 2 := by
      calc
        _ = R ^ 2 * (Real.cos (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) ^ 2 +
            Real.sin (2 * Real.pi * (j.val : ℝ) / (M : ℝ)) ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    obtain ⟨i, hi⟩ := hcov _ _ hboundary.le
    apply Finset.mem_biUnion.2
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [S, hi]
  have hcard : (M : ℝ) ≤ ((Finset.univ.biUnion S).card : ℝ) := by
    have hnat : M ≤ (Finset.univ.biUnion S).card := by
      simpa using Finset.card_le_card hcover
    exact_mod_cast hnat
  have hbi : ((Finset.univ.biUnion S).card : ℝ) ≤
      ∑ i : Fin k, ((S i).card : ℝ) := by
    exact_mod_cast
      (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := S))
  have hsum : (∑ i : Fin k, ((S i).card : ℝ)) ≤
      ∑ _i : Fin k, ((M : ℝ) * (δ / Real.pi) + 1) :=
    Finset.sum_le_sum fun i _ => hbound i
  have htotal : (∑ _i : Fin k, ((M : ℝ) * (δ / Real.pi) + 1)) =
      (k : ℝ) * ((M : ℝ) * (δ / Real.pi) + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [hcard, hbi, hsum, htotal, hlarge]

theorem cover4_optimal {R : ℝ} {c : Fin 4 → ℝ × ℝ} (hcov : CoversDisk 4 R c) :
    R ≤ Real.sqrt 2 := by
  have h := cover_radius_le_inv_sin (k := 4) (by norm_num) hcov
  have hsin : Real.sin (Real.pi / ((4 : ℕ) : ℝ)) = Real.sqrt 2 / 2 := by
    norm_num [Real.sin_pi_div_four]
  rw [hsin] at h
  convert h using 1
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem cover4_isGreatest :
    IsGreatest {R : ℝ | ∃ c : Fin 4 → ℝ × ℝ, CoversDisk 4 R c} (Real.sqrt 2) := by
  constructor
  · let c : Fin 4 → ℝ × ℝ :=
      ![(Arxiv2306_09216.Covering.s, Arxiv2306_09216.Covering.s),
        (Arxiv2306_09216.Covering.s, -Arxiv2306_09216.Covering.s),
        (-Arxiv2306_09216.Covering.s, Arxiv2306_09216.Covering.s),
        (-Arxiv2306_09216.Covering.s, -Arxiv2306_09216.Covering.s)]
    refine ⟨c, ?_⟩
    intro x y hxy
    have h2 : x ^ 2 + y ^ 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    obtain ⟨cx, cy, hcx, hcy, hdist⟩ := Arxiv2306_09216.Covering.cover4 x y h2
    rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl
    · exact ⟨0, by simpa [c] using hdist⟩
    · exact ⟨1, by simpa [c] using hdist⟩
    · exact ⟨2, by simpa [c] using hdist⟩
    · exact ⟨3, by simpa [c] using hdist⟩
  · intro R hR
    obtain ⟨c, hc⟩ := hR
    exact cover4_optimal hc

theorem cover3_achievable :
    ∃ c : Fin 3 → ℝ × ℝ, CoversDisk 3 (2 / Real.sqrt 3) c := by
  let s : ℝ := Real.sqrt 3
  have hs : s ^ 2 = 3 := by
    dsimp [s]
    rw [Real.sq_sqrt] <;> norm_num
  have hs0 : 0 < s := by
    dsimp [s]
    positivity
  have hs9 : s ^ 2 / 9 = 1 / 3 := by rw [hs]; norm_num
  have hR : 2 / s = 2 * s / 3 := by
    field_simp
    nlinarith [hs]
  have hR0 : 2 / Real.sqrt 3 = 2 * s / 3 := by
    simpa [s] using hR
  have key : ∀ x y : ℝ,
      let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
      r ≤ 2 * x ∨ r ≤ -x + s * y ∨ r ≤ -x - s * y := by
    intro x y
    dsimp only
    set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2) with hrdef
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
      rw [hrdef, Real.sq_sqrt]
      positivity
    by_cases h0 : r ≤ 2 * x
    · exact Or.inl h0
    · have h0' : 2 * x < r := lt_of_not_ge h0
      right
      by_cases hy : 0 ≤ y
      · left
        by_contra h1
        have h1' : -x + s * y < r := lt_of_not_ge h1
        have hsy : 0 ≤ s * y := mul_nonneg hs0.le hy
        have hrx : 0 < r + x := by linarith
        have hprod : 0 < (r - 2 * x) * (r + x) :=
          mul_pos (by linarith) hrx
        have hfactor : 0 < (r + x - s * y) * (r + x + s * y) :=
          mul_pos (by linarith) (by linarith)
        have hsquare0 : (s * y) ^ 2 < (r + x) ^ 2 := by
          nlinarith [hfactor]
        have hsquare : 3 * y ^ 2 < (r + x) ^ 2 := by
          calc
            3 * y ^ 2 = (s * y) ^ 2 := by rw [mul_pow, hs]
            _ < (r + x) ^ 2 := hsquare0
        nlinarith [hprod, hsquare, hr2]
      · right
        by_contra h2
        have h2' : -x - s * y < r := lt_of_not_ge h2
        have hsy : s * y ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs0.le (le_of_not_ge hy)
        have hrx : 0 < r + x := by linarith
        have hprod : 0 < (r - 2 * x) * (r + x) :=
          mul_pos (by linarith) hrx
        have hfactor : 0 < (r + x + s * y) * (r + x - s * y) :=
          mul_pos (by linarith) (by linarith)
        have hsquare0 : (-s * y) ^ 2 < (r + x) ^ 2 := by
          nlinarith [hfactor]
        have hsquare : 3 * y ^ 2 < (r + x) ^ 2 := by
          calc
            3 * y ^ 2 = (s * y) ^ 2 := by rw [mul_pow, hs]
            _ = (-s * y) ^ 2 := by ring
            _ < (r + x) ^ 2 := hsquare0
        nlinarith [hprod, hsquare, hr2]
  let c : Fin 3 → ℝ × ℝ := ![(s / 3, 0), (-s / 6, 1 / 2), (-s / 6, -1 / 2)]
  refine ⟨c, ?_⟩
  intro x y hxy
  rw [hR0] at hxy
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt]
    positivity
  have hrle : r ≤ 2 * s / 3 := by
    apply le_of_sq_le_sq ?_ (by positivity)
    rw [hr2]
    exact hxy
  have hquad : r ^ 2 + 1 / 3 - (s / 3) * r ≤ 1 := by
    have hprod : (r - 2 * s / 3) * (r + s / 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    nlinarith [hprod, hs9]
  have hkey := key x y
  dsimp only at hkey
  change r ≤ 2 * x ∨ r ≤ -x + s * y ∨ r ≤ -x - s * y at hkey
  rcases hkey with h0 | h1 | h2
  · refine ⟨0, ?_⟩
    change (x - s / 3) ^ 2 + (y - 0) ^ 2 ≤ 1
    have hmul : (s / 3) * r ≤ (s / 3) * (2 * x) :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have hid : (x - s / 3) ^ 2 + (y - 0) ^ 2 = r ^ 2 + 1 / 3 - (s / 3) * (2 * x) := by
      linear_combination -hr2 + (1 / 9) * hs
    rw [hid]
    linarith
  · refine ⟨1, ?_⟩
    change (x - -s / 6) ^ 2 + (y - 1 / 2) ^ 2 ≤ 1
    have hmul : (s / 3) * r ≤ (s / 3) * (-x + s * y) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hid : (x - -s / 6) ^ 2 + (y - 1 / 2) ^ 2 =
        r ^ 2 + 1 / 3 - (s / 3) * (-x + s * y) := by
      linear_combination -hr2 + (1 / 36 + y / 3) * hs
    rw [hid]
    linarith
  · refine ⟨2, ?_⟩
    change (x - -s / 6) ^ 2 + (y - -1 / 2) ^ 2 ≤ 1
    have hmul : (s / 3) * r ≤ (s / 3) * (-x - s * y) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hid : (x - -s / 6) ^ 2 + (y - -1 / 2) ^ 2 =
        r ^ 2 + 1 / 3 - (s / 3) * (-x - s * y) := by
      linear_combination -hr2 + (1 / 36 - y / 3) * hs
    rw [hid]
    linarith

theorem cover3_isGreatest :
    IsGreatest {R : ℝ | ∃ c : Fin 3 → ℝ × ℝ, CoversDisk 3 R c} (2 / Real.sqrt 3) := by
  constructor
  · exact cover3_achievable
  · rintro R ⟨c, hc⟩
    have h := cover_radius_le_inv_sin (k := 3) (by norm_num) hc
    norm_num at h
    exact h

theorem cover7_achievable :
    ∃ c : Fin 7 → ℝ × ℝ, CoversDisk 7 2 c := by
  let s : ℝ := Real.sqrt 3
  have hs : s ^ 2 = 3 := by
    dsimp [s]
    rw [Real.sq_sqrt]
    norm_num
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 3
  have hs_mul (z : ℝ) : s ^ 2 * z ^ 2 = 3 * z ^ 2 := by rw [hs]
  have sector_cover : ∀ {x y cx cy : ℝ},
      cx ^ 2 + cy ^ 2 = 3 →
      1 ≤ x ^ 2 + y ^ 2 →
      x ^ 2 + y ^ 2 ≤ 4 →
      0 ≤ x * cx + y * cy →
      9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * cx + y * cy) ^ 2 →
      (x - cx) ^ 2 + (y - cy) ^ 2 ≤ 1 := by
    intro x y cx cy hc hq1 hq4 hd hproj
    have hqprod : 0 ≤ (x ^ 2 + y ^ 2 - 1) * (4 - (x ^ 2 + y ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hq4)
    have hsq : (x ^ 2 + y ^ 2 + 2) ^ 2 ≤ (2 * (x * cx + y * cy)) ^ 2 := by
      nlinarith
    have hle : x ^ 2 + y ^ 2 + 2 ≤ 2 * (x * cx + y * cy) :=
      le_of_sq_le_sq hsq (mul_nonneg (by norm_num) hd)
    nlinarith
  let c : Fin 7 → ℝ × ℝ :=
    ![(0, 0), (s, 0), (s / 2, 3 / 2), (-s / 2, 3 / 2), (-s, 0),
      (-s / 2, -3 / 2), (s / 2, -3 / 2)]
  refine ⟨c, ?_⟩
  intro x y hxy
  by_cases hq : x ^ 2 + y ^ 2 ≤ 1
  · exact ⟨0, by simpa [c] using hq⟩
  · have hq1 : 1 ≤ x ^ 2 + y ^ 2 := by linarith
    have hq4 : x ^ 2 + y ^ 2 ≤ 4 := by nlinarith
    rcases le_total 0 x with hx | hx
    · rcases le_total 0 y with hy | hy
      · by_cases hsec : 3 * y ^ 2 ≤ x ^ 2
        · refine ⟨1, ?_⟩
          have hc : s ^ 2 + (0 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * s + y * 0 := by
            nlinarith [mul_nonneg hx hs0]
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * s + y * 0) ^ 2 := by
            nlinarith [hs_mul x]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
        · have hx2 : x ^ 2 < 3 * y ^ 2 := by linarith
          have hsy : x ≤ s * y := by
            apply le_of_sq_le_sq ?_ (mul_nonneg hs0 hy)
            have hsq : (s * y) ^ 2 = 3 * y ^ 2 := by
              calc
                (s * y) ^ 2 = s ^ 2 * y ^ 2 := by ring
                _ = 3 * y ^ 2 := hs_mul y
            nlinarith
          refine ⟨2, ?_⟩
          have hc : (s / 2) ^ 2 + (3 / 2 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * (s / 2) + y * (3 / 2) := by
            nlinarith [mul_nonneg hx hs0]
          have hprod : 0 ≤ x * (s * y - x) :=
            mul_nonneg hx (sub_nonneg.mpr hsy)
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * (s / 2) + y * (3 / 2)) ^ 2 := by
            nlinarith [hs_mul x, hprod]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
      · have hy' : 0 ≤ -y := neg_nonneg.mpr hy
        by_cases hsec : 3 * y ^ 2 ≤ x ^ 2
        · refine ⟨1, ?_⟩
          have hc : s ^ 2 + (0 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * s + y * 0 := by
            nlinarith [mul_nonneg hx hs0]
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * s + y * 0) ^ 2 := by
            nlinarith [hs_mul x]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
        · have hx2 : x ^ 2 < 3 * y ^ 2 := by linarith
          have hsy : x ≤ s * (-y) := by
            apply le_of_sq_le_sq ?_ (mul_nonneg hs0 hy')
            have hsq : (s * (-y)) ^ 2 = 3 * y ^ 2 := by
              calc
                (s * (-y)) ^ 2 = s ^ 2 * y ^ 2 := by ring
                _ = 3 * y ^ 2 := hs_mul y
            nlinarith
          refine ⟨6, ?_⟩
          have hc : (s / 2) ^ 2 + (-3 / 2 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * (s / 2) + y * (-3 / 2) := by
            nlinarith [mul_nonneg hx hs0]
          have hprod : 0 ≤ x * (s * (-y) - x) :=
            mul_nonneg hx (sub_nonneg.mpr hsy)
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * (s / 2) + y * (-3 / 2)) ^ 2 := by
            nlinarith [hs_mul x, hprod]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
    · rcases le_total 0 y with hy | hy
      · by_cases hsec : 3 * y ^ 2 ≤ x ^ 2
        · refine ⟨4, ?_⟩
          have hc : (-s) ^ 2 + (0 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * (-s) + y * 0 := by
            nlinarith [mul_nonneg (neg_nonneg.mpr hx) hs0]
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * (-s) + y * 0) ^ 2 := by
            nlinarith [hs_mul x]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
        · have hx2 : x ^ 2 < 3 * y ^ 2 := by linarith
          have hsy : -x ≤ s * y := by
            apply le_of_sq_le_sq ?_ (mul_nonneg hs0 hy)
            have hsq : (s * y) ^ 2 = 3 * y ^ 2 := by
              calc
                (s * y) ^ 2 = s ^ 2 * y ^ 2 := by ring
                _ = 3 * y ^ 2 := hs_mul y
            nlinarith
          refine ⟨3, ?_⟩
          have hc : (-s / 2) ^ 2 + (3 / 2 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * (-s / 2) + y * (3 / 2) := by
            nlinarith [mul_nonneg (neg_nonneg.mpr hx) hs0]
          have hfac : 0 ≤ s * y - (-x) := sub_nonneg.mpr hsy
          have hprod : 0 ≤ (-x) * (s * y - (-x)) :=
            mul_nonneg (neg_nonneg.mpr hx) hfac
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * (-s / 2) + y * (3 / 2)) ^ 2 := by
            nlinarith [hs_mul x, hprod]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
      · have hy' : 0 ≤ -y := neg_nonneg.mpr hy
        by_cases hsec : 3 * y ^ 2 ≤ x ^ 2
        · refine ⟨4, ?_⟩
          have hc : (-s) ^ 2 + (0 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * (-s) + y * 0 := by
            nlinarith [mul_nonneg (neg_nonneg.mpr hx) hs0]
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * (-s) + y * 0) ^ 2 := by
            nlinarith [hs_mul x]
          simpa [c] using sector_cover hc hq1 hq4 hd hp
        · have hx2 : x ^ 2 < 3 * y ^ 2 := by linarith
          have hsy : -x ≤ s * (-y) := by
            apply le_of_sq_le_sq ?_ (mul_nonneg hs0 hy')
            have hsq : (s * (-y)) ^ 2 = 3 * y ^ 2 := by
              calc
                (s * (-y)) ^ 2 = s ^ 2 * y ^ 2 := by ring
                _ = 3 * y ^ 2 := hs_mul y
            nlinarith
          refine ⟨5, ?_⟩
          have hc : (-s / 2) ^ 2 + (-3 / 2 : ℝ) ^ 2 = 3 := by nlinarith
          have hd : 0 ≤ x * (-s / 2) + y * (-3 / 2) := by
            nlinarith [mul_nonneg (neg_nonneg.mpr hx) hs0]
          have hfac : 0 ≤ s * (-y) - (-x) := sub_nonneg.mpr hsy
          have hprod : 0 ≤ (-x) * (s * (-y) - (-x)) :=
            mul_nonneg (neg_nonneg.mpr hx) hfac
          have hp : 9 * (x ^ 2 + y ^ 2) ≤ 4 * (x * (-s / 2) + y * (-3 / 2)) ^ 2 := by
            nlinarith [hs_mul x, hprod]
          simpa [c] using sector_cover hc hq1 hq4 hd hp

end Arxiv2306_09216.Claims17_18
