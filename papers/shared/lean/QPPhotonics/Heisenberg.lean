/-
QPPhotonics.Heisenberg: Hamiltonian dynamics, now taken from foundation-ax
`QITFoundation.Postulates.Dynamics` (foundation-ax). The definitions
`generator`, `hamEvolution`, `cmean` and the theorems `generator_mem_skewAdjoint`,
`expectation_eq_re_cmean`, `hasDerivAt_real_of_complex`, `heisenberg_mean` are re-exported from
`AxQM.Observable` / `AxQM.PureState` (no local copies). The linearity lemmas for
`cmean` stay here.
-/
import QITFoundation.Postulates.Dynamics

namespace QPPhotonics

open AxQM Complex ContinuousLinearMap

export AxQM.Observable (generator generator_mem_skewAdjoint hamEvolution
  hasDerivAt_real_of_complex heisenberg_mean)
export AxQM.PureState (cmean expectation_eq_re_cmean)

noncomputable section

variable {S : QSystem}

lemma cmean_add (ψ : PureState S) (X Y : S →L[ℂ] S) :
    cmean ψ (X + Y) = cmean ψ X + cmean ψ Y := by
  simp [cmean, inner_add_right]

lemma cmean_sub (ψ : PureState S) (X Y : S →L[ℂ] S) :
    cmean ψ (X - Y) = cmean ψ X - cmean ψ Y := by
  simp [cmean, inner_sub_right]

lemma cmean_smul (ψ : PureState S) (c : ℂ) (X : S →L[ℂ] S) :
    cmean ψ (c • X) = c * cmean ψ X := by
  simp [cmean, inner_smul_right]

lemma cmean_one (ψ : PureState S) : cmean ψ 1 = 1 := by
  simp [cmean, inner_self_eq_norm_sq_to_K, ψ.normalized]

lemma cmean_zero (ψ : PureState S) : cmean ψ 0 = 0 := by simp [cmean]

end

end QPPhotonics
