/-
Single home for the Lee-router declarations shared by the kernel, stationary-moment,
and rate-bound modules.

`Arxiv2005_01852.LeeRouter.states`, `binom`, `kernel`, `IsStationary`, `absMean`, `sqMean`, and the
lemmas below were copied verbatim in those modules. The copies were textually identical,
so this file keeps one of them. The theorem names and statements stay where they are.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Polynomial.Bernstein

open Finset

namespace Arxiv2005_01852.LeeRouter

/-- Binomial probability mass `P[Bino(N, p) = k] = C(N,k) p^k (1-p)^(N-k)`. -/
noncomputable def binom (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- Number of fresh attempts on the left link, Suppl. Eq. (1), with `n = m/2` registers per bank:
`Bino(m/2 - Δ, p)` if `Δ ≥ 0`, `Bino(m/2, p)` if `Δ < 0`. -/
def nLeft (n : ℕ) (d : ℤ) : ℕ := if 0 ≤ d then n - d.toNat else n

/-- Number of fresh attempts on the right link, Suppl. Eq. (1):
`Bino(m/2, p)` if `Δ ≥ 0`, `Bino(m/2 + Δ, p)` if `Δ < 0`. -/
def nRight (n : ℕ) (d : ℤ) : ℕ := if 0 ≤ d then n else n - (-d).toNat

/-- The state space of the signed backlog `Δ_t` for a router with `m = 2n` registers. -/
def states (n : ℕ) : Finset ℤ := Icc (-(n : ℤ)) n

/-- Transition kernel `P[Δ_{t+1} = e | Δ_t = d]` of the Markov chain
`Δ_{t+1} = Δ_t + B_l - B_r` with independent binomials `B_l`, `B_r` as in Suppl. Eq. (1). -/
noncomputable def kernel (n : ℕ) (p : ℝ) (d e : ℤ) : ℝ :=
  ∑ a ∈ range (nLeft n d + 1), ∑ b ∈ range (nRight n d + 1),
    if d + (a : ℤ) - (b : ℤ) = e then binom (nLeft n d) p a * binom (nRight n d) p b else 0

/-- `π` is a stationary distribution of the backlog chain on `states n`. -/
def IsStationary (n : ℕ) (p : ℝ) (π : ℤ → ℝ) : Prop :=
  (∀ d ∈ states n, 0 ≤ π d) ∧
  (∑ d ∈ states n, π d = 1) ∧
  (∀ e ∈ states n, π e = ∑ d ∈ states n, π d * kernel n p d e)

/-- `E|Δ|` under `π`. -/
noncomputable def absMean (n : ℕ) (π : ℤ → ℝ) : ℝ := ∑ d ∈ states n, π d * |(d : ℝ)|

/-- `E[Δ²]` under `π`. -/
noncomputable def sqMean (n : ℕ) (π : ℤ → ℝ) : ℝ := ∑ d ∈ states n, π d * (d : ℝ) ^ 2

lemma binom_eval (N : ℕ) (p : ℝ) (k : ℕ) :
    binom N p k = (bernsteinPolynomial ℝ N k).eval p := by
  simp [binom, bernsteinPolynomial]

lemma binom_sum0 (N : ℕ) (p : ℝ) : ∑ a ∈ range (N + 1), binom N p a = 1 := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ N)
  simpa [Polynomial.eval_finsetSum, ← binom_eval] using h

lemma binom_sum1 (N : ℕ) (p : ℝ) :
    ∑ a ∈ range (N + 1), binom N p a * (a : ℝ) = N * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ N)
  simp only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, ← binom_eval, Polynomial.eval_X] at h
  rw [← h]
  exact sum_congr rfl fun _ _ => by ring

lemma natCast_mul_pred (a : ℕ) : ((a * (a - 1) : ℕ) : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | a
  · simp
  · push_cast [Nat.add_sub_cancel]; ring

lemma binom_sum2 (N : ℕ) (p : ℝ) :
    ∑ a ∈ range (N + 1), binom N p a * (a : ℝ) ^ 2 = N * (N - 1) * p ^ 2 + N * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_mul_smul ℝ N)
  simp only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, ← binom_eval, Polynomial.eval_X, Polynomial.eval_pow,
    natCast_mul_pred] at h
  rw [← h, ← binom_sum1 N p, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- First and second moments of a binomial, packaged as one quadratic-moment identity. -/
lemma quad_sum (N : ℕ) (p c0 c1 c2 : ℝ) :
    ∑ i ∈ range (N + 1), binom N p i * (c0 + c1 * i + c2 * (i : ℝ) ^ 2) =
      c0 + c1 * (N * p) + c2 * (N * (N - 1) * p ^ 2 + N * p) := by
  have e : ∑ i ∈ range (N + 1), binom N p i * (c0 + c1 * i + c2 * (i : ℝ) ^ 2) =
      c0 * ∑ i ∈ range (N + 1), binom N p i + c1 * ∑ i ∈ range (N + 1), binom N p i * (i : ℝ) +
        c2 * ∑ i ∈ range (N + 1), binom N p i * (i : ℝ) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, binom_sum0, binom_sum1, binom_sum2]; ring

/-- One step of the chain never leaves `[-n, n]`. -/
lemma mem_states_step {n : ℕ} {d : ℤ} (hd : d ∈ states n) {a b : ℕ}
    (ha : a < nLeft n d + 1) (hb : b < nRight n d + 1) : d + (a : ℤ) - (b : ℤ) ∈ states n := by
  simp only [states, mem_Icc] at hd ⊢
  simp only [nLeft, nRight] at ha hb
  split_ifs at ha hb with h <;> omega

/-- Expectation of `g(Δ_{t+1})` given `Δ_t = d`, as a double binomial sum. -/
lemma kernel_sum (n : ℕ) (p : ℝ) (d : ℤ) (hd : d ∈ states n) (g : ℤ → ℝ) :
    ∑ e ∈ states n, kernel n p d e * g e =
      ∑ a ∈ range (nLeft n d + 1), ∑ b ∈ range (nRight n d + 1),
        binom (nLeft n d) p a * binom (nRight n d) p b * g (d + a - b) := by
  unfold kernel
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b hb => ?_
  simp_rw [ite_mul, zero_mul]
  have hm := mem_states_step hd (mem_range.mp ha) (mem_range.mp hb)
  rw [Finset.sum_ite_eq]
  simp [hm]

lemma nLR_cast (n : ℕ) (d : ℤ) (hd : d ∈ states n) :
    (nLeft n d : ℝ) - nRight n d = -d ∧
      (nLeft n d : ℝ) + nRight n d = 2 * n - |(d : ℝ)| := by
  simp only [states, mem_Icc] at hd
  have hL : ((nLeft n d : ℕ) : ℤ) = if 0 ≤ d then (n : ℤ) - d else n := by
    unfold nLeft; split_ifs <;> omega
  have hR : ((nRight n d : ℕ) : ℤ) = if 0 ≤ d then (n : ℤ) else n + d := by
    unfold nRight; split_ifs <;> omega
  have cL : (nLeft n d : ℝ) = (((nLeft n d : ℕ) : ℤ) : ℝ) := by norm_cast
  have cR : (nRight n d : ℝ) = (((nRight n d : ℕ) : ℤ) : ℝ) := by norm_cast
  rw [cL, cR, hL, hR]
  split_ifs with h
  · have : (0 : ℝ) ≤ d := by exact_mod_cast h
    rw [abs_of_nonneg this]; push_cast; constructor <;> ring
  · have : (d : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
    rw [abs_of_neg this]; push_cast; constructor <;> ring

/-- Conditional mean: `E[Δ' | Δ = d] = d (1 - p)`. -/
lemma cond_mean (n : ℕ) (p : ℝ) (d : ℤ) (hd : d ∈ states n) :
    ∑ e ∈ states n, kernel n p d e * (e : ℝ) = d * (1 - p) := by
  rw [kernel_sum n p d hd (fun e => (e : ℝ))]
  set L := nLeft n d
  set R := nRight n d
  have inner : ∀ a ∈ range (L + 1),
      ∑ b ∈ range (R + 1), binom L p a * binom R p b * (((d + a - b : ℤ)) : ℝ) =
        binom L p a * (((d : ℝ) - R * p) + 1 * a + 0 * (a : ℝ) ^ 2) := by
    intro a _
    calc ∑ b ∈ range (R + 1), binom L p a * binom R p b * (((d + a - b : ℤ)) : ℝ)
        = binom L p a * ∑ b ∈ range (R + 1),
            binom R p b * (((d : ℝ) + a) + (-1) * b + 0 * (b : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
      _ = _ := by rw [quad_sum]; ring
  rw [sum_congr rfl inner, quad_sum]
  obtain ⟨h1, -⟩ := nLR_cast n d hd
  linear_combination p * h1

/-- Conditional second moment: `E[Δ'² | Δ = d] = d²(1-p)² + (m - |d|) p (1-p)`. -/
lemma cond_sq (n : ℕ) (p : ℝ) (d : ℤ) (hd : d ∈ states n) :
    ∑ e ∈ states n, kernel n p d e * (e : ℝ) ^ 2 =
      (d : ℝ) ^ 2 * (1 - p) ^ 2 + (2 * n - |(d : ℝ)|) * p * (1 - p) := by
  rw [kernel_sum n p d hd (fun e => (e : ℝ) ^ 2)]
  set L := nLeft n d
  set R := nRight n d
  have inner : ∀ a ∈ range (L + 1),
      ∑ b ∈ range (R + 1), binom L p a * binom R p b * (((d + a - b : ℤ)) : ℝ) ^ 2 =
        binom L p a * (((d : ℝ) ^ 2 - 2 * d * (R * p) + (R * (R - 1) * p ^ 2 + R * p)) +
          (2 * d - 2 * (R * p)) * a + 1 * (a : ℝ) ^ 2) := by
    intro a _
    calc ∑ b ∈ range (R + 1), binom L p a * binom R p b * (((d + a - b : ℤ)) : ℝ) ^ 2
        = binom L p a * ∑ b ∈ range (R + 1),
            binom R p b * (((d : ℝ) + a) ^ 2 + (-2 * ((d : ℝ) + a)) * b + 1 * (b : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
      _ = _ := by rw [quad_sum]; ring
  rw [sum_congr rfl inner, quad_sum]
  obtain ⟨h1, h2⟩ := nLR_cast n d hd
  linear_combination (p ^ 2 * ((L : ℝ) - R) + 2 * d * p - p ^ 2 * d) * h1 + p * (1 - p) * h2

/-- Stationarity turned into a balance equation for `E[Δ²]`. -/
lemma stationary_balance (n : ℕ) (p : ℝ) (π : ℤ → ℝ) (hπ : IsStationary n p π) :
    sqMean n π = (1 - p) ^ 2 * sqMean n π + p * (1 - p) * (2 * n - absMean n π) := by
  obtain ⟨_, hsum, hst⟩ := hπ
  have h1 : sqMean n π =
      ∑ d ∈ states n, π d * ∑ e ∈ states n, kernel n p d e * (e : ℝ) ^ 2 := by
    calc sqMean n π
        = ∑ e ∈ states n, (∑ d ∈ states n, π d * kernel n p d e) * (e : ℝ) ^ 2 := by
          unfold sqMean; exact sum_congr rfl fun e he => by rw [← hst e he]
      _ = _ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring
  nth_rw 1 [h1]
  rw [sum_congr rfl (fun d hd => by rw [cond_sq n p d hd])]
  have e : ∀ d : ℤ, π d * ((d : ℝ) ^ 2 * (1 - p) ^ 2 + (2 * n - |(d : ℝ)|) * p * (1 - p)) =
      (1 - p) ^ 2 * (π d * (d : ℝ) ^ 2) + (p * (1 - p) * (2 * n)) * π d -
        p * (1 - p) * (π d * |(d : ℝ)|) := fun d => by ring
  rw [sum_congr rfl (fun d _ => e d), sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  unfold sqMean absMean
  ring

lemma absMean_nonneg (n : ℕ) (p : ℝ) (π : ℤ → ℝ) (hπ : IsStationary n p π) :
    0 ≤ absMean n π :=
  sum_nonneg fun d hd => mul_nonneg (hπ.1 d hd) (abs_nonneg _)

/-- Exact stationary identity `(2 - p) E[Δ²] = (1 - p)(m - E|Δ|)`, `m = 2n`. -/
lemma stationary_identity (n : ℕ) (p : ℝ) (hp0 : 0 < p) (π : ℤ → ℝ)
    (hπ : IsStationary n p π) :
    (2 - p) * sqMean n π = (1 - p) * (2 * (n : ℝ) - absMean n π) := by
  have hb := stationary_balance n p π hπ
  apply mul_left_cancel₀ hp0.ne'
  linear_combination hb

/-- Second moment bound `E[Δ²] ≤ m(1-p)/(2-p)`. -/
lemma sqMean_le (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (π : ℤ → ℝ)
    (hπ : IsStationary n p π) :
    sqMean n π ≤ 2 * (n : ℝ) * (1 - p) / (2 - p) := by
  have hid := stationary_identity n p hp0 π hπ
  have hA := absMean_nonneg n p π hπ
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end Arxiv2005_01852.LeeRouter
