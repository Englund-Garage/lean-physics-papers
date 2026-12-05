/-
arXiv:2306.09216 (Choi, Davis, Iñesta, Englund — "Quantum Tree Networks").
Swap counts in a k-ary quantum tree network (Sec. IV, Eqs. 1–4).

Model: end nodes are the leaves of the complete k-ary tree of depth n, i.e. digit strings
`Fin n → Fin k` (so `N = kⁿ`); tree nodes are digit lists, the node at depth `j` above a leaf
`u` is the prefix `pre u j`, and routers are the nodes of depth `< n`. The routing path between
two distinct leaves goes up from `u` to the lowest common ancestor and down to `v`; every
router on it performs one entanglement swap.
-/
import Mathlib

set_option autoImplicit false

noncomputable section

open Classical

namespace Arxiv2306_09216.Swaps

/-- Leaves of the complete `k`-ary tree of depth `n`. -/
abbrev Leaf (k n : ℕ) := Fin n → Fin k

variable {k n : ℕ}

/-- The ancestor of leaf `u` at depth `j` (its first `j` digits). -/
def pre (u : Leaf k n) (j : ℕ) : List (Fin k) := (List.ofFn u).take j

theorem exists_diff {u v : Leaf k n} (h : u ≠ v) : ∃ i, ∃ hi : i < n, u ⟨i, hi⟩ ≠ v ⟨i, hi⟩ := by
  by_contra hc
  push Not at hc
  exact h (funext fun i => hc i.1 i.2)

/-- Depth of the lowest common ancestor (length of the common prefix). -/
def lcp (u v : Leaf k n) (h : u ≠ v) : ℕ := Nat.find (exists_diff h)

theorem lcp_lt {u v : Leaf k n} (h : u ≠ v) : lcp u v h < n := by
  exact (Nat.find_spec (exists_diff h)).1

/-- Ancestors at depth `≤ lcp` coincide; at depth `lcp + 1` they differ (the paths branch). -/
theorem pre_lcp {u v : Leaf k n} (h : u ≠ v) :
    (∀ j ≤ lcp u v h, pre u j = pre v j) ∧ pre u (lcp u v h + 1) ≠ pre v (lcp u v h + 1) := by
  constructor
  · intro j hj
    unfold pre
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    have hi : i < lcp u v h := by
      simp at h1; omega
    have := Nat.find_min (exists_diff h) hi
    push Not at this
    exact this _
  · intro heq
    have hl := lcp_lt h
    have hs := (Nat.find_spec (exists_diff h)).2
    apply hs
    show u ⟨lcp u v h, hl⟩ = v ⟨lcp u v h, hl⟩
    have h2 := congrArg (fun l : List (Fin k) => l[lcp u v h]?) heq
    simp only [pre] at h2
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_ofFn, List.getElem?_ofFn] at h2
    simpa [hl] using h2

/-- The routers on the tree path from `u` up to the LCA and down to `v`. -/
def path (u v : Leaf k n) (h : u ≠ v) : List (List (Fin k)) :=
  (List.range (n - lcp u v h)).map (fun i => pre u (n - 1 - i)) ++
    (List.range (n - 1 - lcp u v h)).map (fun i => pre v (lcp u v h + 1 + i))

/-- Every node on the path is a router (depth `< n`), an ancestor of `u` or of `v`, and the LCA
is on it. -/
theorem path_spec {u v : Leaf k n} (h : u ≠ v) :
    (∀ x ∈ path u v h, x.length < n) ∧
      (∀ x ∈ path u v h, (∃ j, x = pre u j) ∨ (∃ j, x = pre v j)) ∧
      pre u (lcp u v h) ∈ path u v h := by
  have hl := lcp_lt h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [path, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> simp [pre] <;> omega
  · intro x hx
    simp only [path, List.mem_append, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · simp only [path, List.mem_append, List.mem_map, List.mem_range]
    left
    exact ⟨n - 1 - lcp u v h, by omega, by congr 1; omega⟩

/-- The number of swaps (routers on the path) is `2(n - lcp) - 1`. -/
theorem path_length {u v : Leaf k n} (h : u ≠ v) :
    (path u v h).length = 2 * (n - lcp u v h) - 1 := by
  have hl := lcp_lt h
  simp [path]
  omega

/-- Sec. IV dense-node claim "maximum number of entanglement swapping is `N_swap = 2 log_k N`":
every path uses at most `2n - 1 < 2 log_k N` swaps (`N = kⁿ`, `log_k N = n`), and `2n - 1` is
attained by leaves in different top-level subtrees. So `2 log_k N` is a (tight up to 1) upper
bound. -/
theorem nswap_dense (hk : 1 < k) {u v : Leaf k n} (h : u ≠ v) :
    Nat.log k (k ^ n) = n ∧ Real.logb k ((k : ℝ) ^ n) = n ∧
      (path u v h).length ≤ 2 * n - 1 ∧ (path u v h).length < 2 * Nat.log k (k ^ n) := by
  have hl := lcp_lt h
  have hlen := path_length h
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hlog := Nat.log_pow hk n
  refine ⟨hlog, ?_, by omega, by omega⟩
  rw [Real.logb_pow, Real.logb_self_eq_one hk', mul_one]

theorem nswap_dense_max (hn : 0 < n) {u v : Leaf k n} (h : u ≠ v)
    (h0 : u ⟨0, hn⟩ ≠ v ⟨0, hn⟩) : (path u v h).length = 2 * n - 1 := by
  have h0' : lcp u v h = 0 := (Nat.find_eq_zero (exists_diff h)).2 ⟨hn, h0⟩
  rw [path_length, h0']
  simp

/-- Eq. (1) with `ε/ε_th = 0.1`: `ε_L = (ε/ε_th)^t ε = 10^{-t} ε`. -/
theorem eq1 (ε εth t : ℝ) (h : ε / εth = 1 / 10) : (ε / εth) ^ t * ε = (10 : ℝ) ^ (-t) * ε := by
  rw [h, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

/-- Eqs. (2)–(3): with `ε₀ = N_swap ε_L = 2 log_k N · 10^{-t} ε` and `ε₀ = ε ≠ 0`, the required
code distance parameter is exactly `t = log₁₀(2 log_k N)`. -/
theorem eq2_3 (S ε t : ℝ) (hS : 0 < S) (hε : ε ≠ 0) :
    S * ((10 : ℝ) ^ (-t) * ε) = ε ↔ t = Real.logb 10 S := by
  have e1 : S * ((10:ℝ) ^ (-t) * ε) = ε ↔ S * (10:ℝ) ^ (-t) = 1 := by
    rw [← mul_assoc]
    constructor
    · intro h1; exact mul_right_cancel₀ hε (by rw [h1, one_mul])
    · intro h1; rw [h1, one_mul]
  have hp : (0:ℝ) < 10 ^ t := Real.rpow_pos_of_pos (by norm_num) t
  rw [e1, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_eq_one_iff_eq hp.ne']
  constructor
  · intro h2; rw [h2, Real.logb_rpow (by norm_num) (by norm_num)]
  · intro h2; rw [h2, Real.rpow_logb (by norm_num) (by norm_num) hS]

/-- Eq. (4) (sparse-node network): with channel-length growth rate `a_k` per layer the swap count
`2 Σ_{i<n} a_kⁱ` equals `2(a_kⁿ - 1)/(a_k - 1)` (`a_k ≠ 1`), reducing to `2n` at `a_k = 1`. -/
theorem eq4 (a : ℝ) (n : ℕ) :
    (a ≠ 1 → 2 * ∑ i ∈ Finset.range n, a ^ i = 2 * (a ^ n - 1) / (a - 1)) ∧
      2 * ∑ i ∈ Finset.range n, (1 : ℝ) ^ i = 2 * n := by
  exact ⟨fun ha => by rw [geom_sum_eq ha]; ring, by simp⟩

end Arxiv2306_09216.Swaps
