/-
arXiv:2306.09216 ("Quantum Tree Networks"): Appendix C growth-rate values for k = 4
(claim 18, partial).
-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.Covering

/-- The four unit-disk centres (±√2/2, ±√2/2). -/
def s : ℝ := Real.sqrt 2 / 2

/-- App C, k = 4 minimal surface covering: the four unit disks centred at (±√2/2, ±√2/2) cover the disk
of radius √2. This is the achievability half of a₄^{2D} = √2. -/
theorem cover4 (x y : ℝ) (h : x ^ 2 + y ^ 2 ≤ 2) :
    ∃ cx cy : ℝ, (cx = s ∨ cx = -s) ∧ (cy = s ∨ cy = -s) ∧ (x - cx) ^ 2 + (y - cy) ^ 2 ≤ 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (x ^ 2 + y ^ 2) ^ 2 ≤ (Real.sqrt 2 * (|x| + |y|)) ^ 2 := by
    rw [mul_pow, h2]
    nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y),
      sq_nonneg x, sq_nonneg y]
  have hq2 : x ^ 2 + y ^ 2 ≤ Real.sqrt 2 * (|x| + |y|) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hq
  unfold s
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at hq2; nlinarith
  · refine ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), Or.inl rfl, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg hx, abs_of_nonpos hy] at hq2; nlinarith
  · refine ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2, Or.inr rfl, Or.inl rfl, ?_⟩
    rw [abs_of_nonpos hx, abs_of_nonneg hy] at hq2; nlinarith
  · refine ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), Or.inr rfl, Or.inr rfl, ?_⟩
    rw [abs_of_nonpos hx, abs_of_nonpos hy] at hq2; nlinarith

/-- The configuration is tight: for every R > √2 the point (R, 0) lies outside all four disks. -/
theorem cover4_tight (R : ℝ) (hR : Real.sqrt 2 < R) (cx cy : ℝ) (hx : cx = s ∨ cx = -s)
    (hy : cy = s ∨ cy = -s) : 1 < (R - cx) ^ 2 + (0 - cy) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold s at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> nlinarith

/-- Square-lattice embedding: the centre of the level-ℓ block with index i (lattice spacing d) is 2^ℓ d (i + 1/2).
Its parent block has index ⌊i/2⌋. -/
def ctr (d : ℝ) (ℓ : ℕ) (i : ℤ) : ℝ := 2 ^ ℓ * d * ((i : ℝ) + 1 / 2)

/-- Per-coordinate offset from a level-ℓ node to its level-(ℓ+1) parent: |offset| = 2^ℓ d/2. -/
theorem sq_offset (d : ℝ) (hd : 0 ≤ d) (ℓ : ℕ) (i : ℤ) :
    |ctr d (ℓ + 1) (i / 2) - ctr d ℓ i| = 2 ^ ℓ * d / 2 := by
  unfold ctr
  rcases Int.emod_two_eq_zero_or_one i with hr | hr
  · have hi : i = 2 * (i / 2) := by omega
    have hiR : (i : ℝ) = 2 * ((i / 2 : ℤ) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hi; push_cast at this; exact this
    rw [hiR, show 2 ^ (ℓ + 1) * d * (((i / 2 : ℤ) : ℝ) + 1 / 2) - 2 ^ ℓ * d * (2 * ((i / 2 : ℤ) : ℝ) + 1 / 2)
      = 2 ^ ℓ * d / 2 by ring]
    exact abs_of_nonneg (by positivity)
  · have hi : i = 2 * (i / 2) + 1 := by omega
    have hiR : (i : ℝ) = 2 * ((i / 2 : ℤ) : ℝ) + 1 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hi; push_cast at this; exact this
    rw [hiR, show 2 ^ (ℓ + 1) * d * (((i / 2 : ℤ) : ℝ) + 1 / 2) - 2 ^ ℓ * d * (2 * ((i / 2 : ℤ) : ℝ) + 1 + 1 / 2)
      = -(2 ^ ℓ * d / 2) by ring, abs_neg]
    exact abs_of_nonneg (by positivity)

/-- App C: the square-lattice channel length at level ℓ is L_ℓ = √2·2^ℓ d/2, so a₄^{sq} = L_{ℓ+1}/L_ℓ = 2. -/
theorem sq_growth (d : ℝ) (hd : 0 < d) (ℓ : ℕ) (i j : ℤ) :
    let L : ℕ → ℤ → ℤ → ℝ := fun ℓ i j =>
      Real.sqrt ((ctr d (ℓ + 1) (i / 2) - ctr d ℓ i) ^ 2 + (ctr d (ℓ + 1) (j / 2) - ctr d ℓ j) ^ 2)
    L ℓ i j = Real.sqrt 2 * 2 ^ ℓ * d / 2 ∧ L (ℓ + 1) (i / 2) (j / 2) / L ℓ i j = 2 := by
  intro L
  have key : ∀ ℓ i j, L ℓ i j = Real.sqrt 2 * 2 ^ ℓ * d / 2 := by
    intro ℓ i j
    simp only [L]
    rw [← sq_abs (ctr d (ℓ + 1) (i / 2) - ctr d ℓ i), sq_offset d hd.le,
      ← sq_abs (ctr d (ℓ + 1) (j / 2) - ctr d ℓ j), sq_offset d hd.le,
      show (2 ^ ℓ * d / 2) ^ 2 + (2 ^ ℓ * d / 2) ^ 2 = 2 * (2 ^ ℓ * d / 2) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  refine ⟨key ℓ i j, ?_⟩
  rw [key, key]
  have : 0 < Real.sqrt 2 := by positivity
  field_simp
  ring

/-- App C: a₄^{sq} = 2 ≠ √2 = a₄^{2D}. -/
theorem sq_ne_2D : (2 : ℝ) ≠ Real.sqrt 2 := by
  intro h
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← h] at this
  norm_num at this

end Arxiv2306_09216.Covering
