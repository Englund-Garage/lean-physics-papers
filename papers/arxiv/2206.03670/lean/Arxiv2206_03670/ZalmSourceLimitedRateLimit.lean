/-
Target `zalm_rate_large_k_limit`.
Source: K. C. Chen, P. Dhara, M. Heuck, Y. Lee, W. Dai, S. Guha, D. Englund, "Zero-Added-Loss
Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks", Phys. Rev. Applied 19, 054029
(2023), doi:10.1103/PhysRevApplied.19.054029, arXiv:2206.03670v3 (equation numbers from arXiv v3).
Sec. VI: "The qTX generates N_k ≡ τ_idle/[(k−1)τ_0] attempts during a single spin's on-duty time. ...
the on-duty spin would actually be active for N = min(N_k, N_max) attempts." Eq. (16) gives p_success(N);
Eq. (17): "Γ̄ = p_success · (k−1)/τ_idle". Eq. (18): "Γ̄ plateaus as k increases indefinitely, at which point
Γ̄ is solely determined by η and τ_0, Γ̄ → η/(1 − (1 − √η)^2) · 2/τ_0 · log(1/(1 − √η))."
Formalized: with N = min(N_k, N_max) real-valued (as Eq. (18) requires, since N_k → 0), Eq. (17) tends to
Eq. (18) as k → ∞, for 0 < η < 1, τ_0, τ_idle, N_max > 0. `Real.log` is the natural log.
-/
import Arxiv2206_03670.ZALM.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Topology

namespace Arxiv2206_03670.ZALM

/-- Attempts per spin on-duty window, `N_k = τ_idle / ((k-1) τ_0)`. -/
noncomputable def Nk (τ0 τidle : ℝ) (k : ℕ) : ℝ := τidle / (((k : ℝ) - 1) * τ0)

/-- Eq. (17): `Γ̄ = p_success(min(N_k, N_max)) · (k-1) / τ_idle`. -/
noncomputable def rate (η τ0 τidle Nmax : ℝ) (k : ℕ) : ℝ :=
  pSuccess η (min (Nk τ0 τidle k) Nmax) * ((k : ℝ) - 1) / τidle

end Arxiv2206_03670.ZALM

open Arxiv2206_03670.ZALM in
/-- Eq. (18): as the number of spins `k → ∞`, `Γ̄ → η/(1-(1-√η)^2) · 2/τ_0 · log(1/(1-√η))`. -/
theorem zalm_rate_large_k_limit (η τ0 τidle Nmax : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (hτ0 : 0 < τ0) (hτi : 0 < τidle) (hN : 0 < Nmax) :
    Tendsto (fun k : ℕ => rate η τ0 τidle Nmax k) atTop
      (𝓝 (η / (1 - (1 - Real.sqrt η) ^ 2) * (2 / τ0) * Real.log (1 / (1 - Real.sqrt η)))) := by
  set r := 1 - Real.sqrt η with hr
  have hs1 : Real.sqrt η < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hη1
  have hr0 : 0 < r := by linarith
  -- `f t = r^(2t)` has derivative `2 log r` at `0`.
  let f : ℝ → ℝ := fun t => r ^ (2 * t)
  have hf : HasDerivAt f (r ^ (2 * (0 : ℝ)) * Real.log r * 2) 0 := by
    have h1 := (Real.hasStrictDerivAt_const_rpow hr0 (2 * (0 : ℝ))).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    exact h1.comp (0 : ℝ) h2
  have hslope := hf.tendsto_slope_zero_right
  -- `N_k → 0⁺`.
  have hden : Tendsto (fun k : ℕ => ((k : ℝ) - 1) * τ0) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1)
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.congr (fun k => by ring)).atTop_mul_const hτ0
  have hNk0 : Tendsto (fun k : ℕ => Nk τ0 τidle k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hNkpos : ∀ᶠ k : ℕ in atTop, 0 < Nk τ0 τidle k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    unfold Nk; apply div_pos hτi; apply mul_pos (by linarith) hτ0
  have hNk : Tendsto (fun k : ℕ => Nk τ0 τidle k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hNk0, hNkpos⟩
  have hcomp := ((hslope.comp hNk).neg.const_mul (η / (1 - r ^ 2))).div_const τ0
  have hlimval : η / (1 - r ^ 2) * -(r ^ (2 * (0 : ℝ)) * Real.log r * 2) / τ0 =
      η / (1 - r ^ 2) * (2 / τ0) * Real.log (1 / r) := by
    rw [one_div, Real.log_inv]; simp; ring
  rw [hlimval] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hNk0.eventually (gt_mem_nhds hN), hNkpos]
    with k hk hlt hpos
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  simp only [Function.comp, f, rate, min_eq_left hlt.le, pSuccess, smul_eq_mul, zero_add,
    mul_zero, Real.rpow_zero]
  rw [← hr]
  unfold Nk
  field_simp
  ring
