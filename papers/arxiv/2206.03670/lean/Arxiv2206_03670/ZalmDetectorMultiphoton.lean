/-
Target `zalm_detector_multiphoton_bound`.
Source: K. C. Chen, P. Dhara, M. Heuck, Y. Lee, W. Dai, S. Guha, D. Englund, "Zero-Added-Loss
Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks", Phys. Rev. Applied 19, 054029
(2023), doi:10.1103/PhysRevApplied.19.054029, arXiv:2206.03670v3 (equation numbers from arXiv v3).
Sec. III.C: "the probability of detecting ≥ 2 photons in one channel within the detector's reset time is
p = 1 − exp(−μ) − μ exp(−μ) following the Poisson distribution." ... "μ = ... = 2.3 × 10^-3. The probability
of detecting ≥ 2 photons is then ~2.7 × 10^-6 ≪ 1".
Formalized: p(μ) ≤ μ²/2 for all μ ≥ 0, and p(μ) ≤ 2.7 × 10^-6 whenever 0 ≤ μ ≤ 2.3 × 10^-3.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Arxiv2206_03670.ZALM

/-- Poisson probability of `≥ 2` photons at mean `μ`. -/
noncomputable def pMulti (μ : ℝ) : ℝ := 1 - Real.exp (-μ) - μ * Real.exp (-μ)

end Arxiv2206_03670.ZALM

open Arxiv2206_03670.ZALM in
/-- Sec. III.C: `1 - e^{-μ} - μ e^{-μ} ≤ μ²/2`, so it is `≤ 2.7e-6` for `μ ≤ 2.3e-3`. -/
theorem zalm_detector_multiphoton_bound :
    (∀ μ : ℝ, 0 ≤ μ → pMulti μ ≤ μ ^ 2 / 2) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ ≤ 23 / 10000 → pMulti μ ≤ 27 / 10000000) := by
  -- `f μ = μ²/2 - pMulti μ` has derivative `μ (1 - e^{-μ}) ≥ 0` on `[0, ∞)` and `f 0 = 0`.
  let f : ℝ → ℝ := fun μ => μ ^ 2 / 2 - pMulti μ
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * (1 - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun μ : ℝ => Real.exp (-μ)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun μ : ℝ => μ ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h3 := (h2.sub (((hasDerivAt_const x (1 : ℝ)).sub h1).sub ((hasDerivAt_id x).mul h1)))
    convert h3 using 1
    · ext μ; simp [f, pMulti]
    · simp; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    exact mul_nonneg hx.le (by linarith)
  have hf0 : f 0 = 0 := by simp [f, pMulti]
  have key : ∀ μ : ℝ, 0 ≤ μ → pMulti μ ≤ μ ^ 2 / 2 := by
    intro μ hμ
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hμ) hμ
    rw [hf0] at this
    simp only [f] at this
    linarith
  refine ⟨key, fun μ h0 h1 => (key μ h0).trans ?_⟩
  nlinarith
