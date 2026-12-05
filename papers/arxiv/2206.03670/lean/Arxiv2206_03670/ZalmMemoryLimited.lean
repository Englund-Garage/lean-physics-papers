/-
Target `zalm_memory_limited_sqrt_eta`.
Source: K. C. Chen, P. Dhara, M. Heuck, Y. Lee, W. Dai, S. Guha, D. Englund, "Zero-Added-Loss
Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks", Phys. Rev. Applied 19, 054029
(2023), doi:10.1103/PhysRevApplied.19.054029, arXiv:2206.03670v3 (equation numbers from arXiv v3).
Eq. (16): "p_success = η ( (1 − (1 − √η)^(2N)) / (1 − (1 − √η)^2) )". Appendix F.1, Eqs. (F3)-(F4): in the
memory-limited regime N_k ≫ 1, "p_success ≈ η ( (1 − e^(−2 N_k √η)) / (2√η) ) ≈ (1/2)√η", so
"Γ̄ scales as √η in the memory-limited regime."
Formalized (exact version of the approximation): for integer N, p_success is the geometric sum
Σ_{i<N} η (1−√η)^(2i); as N → ∞, p_success → √η/(2 − √η); √η/2 ≤ √η/(2 − √η) ≤ √η; and
(√η/(2 − √η))/√η → 1/2 as η → 0⁺.
-/
import Arxiv2206_03670.ZALM.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Topology

open Arxiv2206_03670.ZALM in
/-- Eq. (16) and App. F.1: memory-limited ZALM success probability tends to `√η/(2-√η) ≈ √η/2`. -/
theorem zalm_memory_limited_sqrt_eta (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    (∀ N : ℕ, pSuccess η N = ∑ i ∈ Finset.range N, η * ((1 - Real.sqrt η) ^ 2) ^ i) ∧
    Tendsto (fun N : ℝ => pSuccess η N) atTop (𝓝 (Real.sqrt η / (2 - Real.sqrt η))) ∧
    Real.sqrt η / 2 ≤ Real.sqrt η / (2 - Real.sqrt η) ∧
    Real.sqrt η / (2 - Real.sqrt η) ≤ Real.sqrt η ∧
    Tendsto (fun x : ℝ => (Real.sqrt x / (2 - Real.sqrt x)) / Real.sqrt x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  set s := Real.sqrt η with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hη0
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using hη1
  have hss : s ^ 2 = η := by rw [hs, Real.sq_sqrt hη0.le]
  set r := 1 - s with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hden : 1 - r ^ 2 = s * (2 - s) := by rw [hr]; ring
  have hdenpos : 0 < 1 - r ^ 2 := by rw [hden]; exact mul_pos hs0 (by linarith)
  have hlim : η * (1 / (1 - r ^ 2)) = s / (2 - s) := by
    rw [hden, ← hss]; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N
    unfold pSuccess
    rw [← hs, ← hr, Real.rpow_mul hr0.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, ← Finset.mul_sum, geom_sum_eq (by nlinarith)]
    congr 1
    rw [div_eq_div_iff (by linarith) (by nlinarith)]
    ring
  · have h0 : Tendsto (fun N : ℝ => r ^ (2 * N)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one r (by linarith) hr1).comp
        (tendsto_id.const_mul_atTop two_pos)
    have : Tendsto (fun N : ℝ => η * ((1 - r ^ (2 * N)) / (1 - r ^ 2))) atTop
        (𝓝 (η * ((1 - 0) / (1 - r ^ 2)))) :=
      ((tendsto_const_nhds.sub h0).div_const _).const_mul η
    rw [sub_zero, hlim] at this
    exact this
  · exact div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith)
  · rw [div_le_iff₀ (by linarith)]; nlinarith
  · have hcont : Tendsto (fun x : ℝ => 1 / (2 - Real.sqrt x)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Tendsto (fun x : ℝ => 1 / (2 - Real.sqrt x)) (𝓝 0) (𝓝 (1 / (2 - Real.sqrt 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub
          (Real.continuous_sqrt.tendsto 0)) (by simp)
      simpa using this
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    field_simp
