/-
arXiv 2306.09216 (Quantum Tree Networks) — Appendix B (activation probabilities, Table I).
Model: ordered pairs (u, v) of end nodes drawn uniformly (with replacement) from k-ary leaf labels;
a router at depth y is labelled by a length-y prefix x.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

namespace Arxiv2306_09216.Activation

open Finset

/-- "Branch" count: pairs with exactly one endpoint in the router's subtree `s`:
`#{(u,v) : (u ∈ s) ≠ (v ∈ s)} = 2·|s|·(|α| − |s|)`. -/
theorem branch_card {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    ((univ : Finset (α × α)).filter (fun p => (p.1 ∈ s) ≠ (p.2 ∈ s))).card =
      2 * s.card * (Fintype.card α - s.card) := by
  have h : (univ : Finset (α × α)).filter (fun p => (p.1 ∈ s) ≠ (p.2 ∈ s)) = s ×ˢ sᶜ ∪ sᶜ ×ˢ s := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, mem_compl, ne_eq, eq_iff_iff]
    tauto
  rw [h, card_union_of_disjoint, card_product, card_product, card_compl]
  · ring
  · rw [disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    simp only [mem_product, mem_compl] at h1 h2
    tauto

/-- Leaf labels split as (length-y prefix, next digit, remaining m digits). -/
abbrev Leaf (k y m : ℕ) := (Fin y → Fin k) × Fin k × (Fin m → Fin k)

/-- "Root" count: pairs whose routing path peaks at router `x` (both endpoints carry prefix `x`
and differ in the next digit): `k(k−1)·(k^m)²`. -/
theorem root_card (k y m : ℕ) (x : Fin y → Fin k) :
    ((univ : Finset (Leaf k y m × Leaf k y m)).filter
        (fun p => p.1.1 = x ∧ p.2.1 = x ∧ p.1.2.1 ≠ p.2.2.1)).card =
      (k * k - k) * (k ^ m * k ^ m) := by
  have hinj : Function.Injective (fun q : (Fin k × Fin k) × ((Fin m → Fin k) × (Fin m → Fin k)) =>
      (((x, q.1.1, q.2.1), (x, q.1.2, q.2.2)) : Leaf k y m × Leaf k y m)) := by
    rintro ⟨⟨a, b⟩, ⟨r1, r2⟩⟩ ⟨⟨a', b'⟩, ⟨r1', r2'⟩⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨-, h1, h2⟩, -, h3, h4⟩ := h
    subst h1 h2 h3 h4
    rfl
  have h : ((univ : Finset (Leaf k y m × Leaf k y m)).filter
        (fun p => p.1.1 = x ∧ p.2.1 = x ∧ p.1.2.1 ≠ p.2.2.1)) =
      ((univ : Finset (Fin k)).offDiag ×ˢ (univ : Finset ((Fin m → Fin k) × (Fin m → Fin k)))).image
        (fun q => (((x, q.1.1, q.2.1), (x, q.1.2, q.2.2)) : Leaf k y m × Leaf k y m)) := by
    ext ⟨⟨x1, a, r1⟩, ⟨x2, b, r2⟩⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, mem_offDiag, Prod.exists,
      Prod.mk.injEq, and_true]
    constructor
    · rintro ⟨rfl, rfl, hab⟩
      exact ⟨a, b, r1, r2, hab, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', b', r1', r2', hab, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, hab⟩
  rw [h, card_image_of_injective _ hinj, card_product, offDiag_card]
  simp

/-- Root probability (Table I): `k(k−1)k^{2m} / k^{2(y+1+m)} = k^{−2y}(k−1)/k`. -/
theorem root_prob (k y m : ℕ) (hk : 0 < k) :
    ((k : ℝ) * k - k) * ((k : ℝ) ^ m * k ^ m) / ((k : ℝ) ^ (y + 1 + m)) ^ 2 =
      ((k : ℝ) ^ y)⁻¹ ^ 2 * ((k - 1) / k) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

/-- Branch probability with `q = k^{−y} = |s|/N`: `2|s|(N−|s|)/N² = 2q(1−q) = 2(1−p)p`,
where `p = p_{k,y} = 1 − (1/k)^y`. -/
theorem branch_prob (N S : ℝ) (hN : N ≠ 0) :
    2 * S * (N - S) / N ^ 2 = 2 * (1 - (1 - S / N)) * (1 - S / N) := by
  field_simp
  ring

/-- Table I "branch" entry as printed, `(1 − p²)·p`, is not the exact branch probability
`2(1−p)p` of this model (e.g. k = 2, y = 1: printed 3/8, exact 1/2); they agree to leading
order as p → 1. -/
theorem branch_as_printed_ne :
    let p : ℝ := 1 - (1 / 2) ^ 1
    (1 - p ^ 2) * p ≠ 2 * (1 - p) * p := by
  norm_num

/-- Leading order: total activation `2q(1−q) + q²(k−1)/k` is within `2q²` of `2q = 2k^{−y}`
(for `0 ≤ q`, `k ≥ 1`); this is the paper's "≈ 2k^{−y}". -/
theorem total_approx (q k : ℝ) (hq : 0 ≤ q) (hk : 1 ≤ k) :
    |2 * q * (1 - q) + q ^ 2 * ((k - 1) / k) - 2 * q| ≤ 2 * q ^ 2 := by
  have ht0 : 0 ≤ (k - 1) / k := div_nonneg (by linarith) (by linarith)
  have ht1 : (k - 1) / k ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq2 := sq_nonneg q
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hq2 ht0, mul_le_mul_of_nonneg_left ht1 hq2]

/-- The as-printed branch `(1−p²)p` (with `q = 1−p`) is also within `3q²` of `2q`, so the
paper's approximation `≈ 2k^{−y}` stands. -/
theorem printed_approx (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    |(1 - (1 - q) ^ 2) * (1 - q) - 2 * q| ≤ 3 * q ^ 2 := by
  rw [abs_le]
  constructor <;> nlinarith [pow_nonneg hq 3, mul_le_mul_of_nonneg_left hq1 (sq_nonneg q)]

end Arxiv2306_09216.Activation
