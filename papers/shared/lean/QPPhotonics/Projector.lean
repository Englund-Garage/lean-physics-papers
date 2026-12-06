/-
QPPhotonics.Projector: rank-one projector observables `|ψ⟩⟨ψ|` on any foundation-ax system, and
the Born-rule overlap `⟨φ|ψ⟩⟨ψ|φ⟩ = |⟨ψ|φ⟩|²` (state fidelity with a pure target).
-/
import QITFoundation.Postulates.Observable
import Mathlib.Analysis.InnerProductSpace.Positive

namespace QPPhotonics

open AxQM InnerProductSpace

noncomputable section

variable {S : QSystem}

/-- The projector `|ψ⟩⟨ψ|` onto a pure state, as an observable. -/
def projObs (ψ : PureState S) : Observable S where
  op := rankOne ℂ ψ.vec ψ.vec
  selfAdjoint := (isPositive_rankOne_self ψ.vec).isSelfAdjoint

/-- Born rule for a pure target: `⟨φ| (|ψ⟩⟨ψ|) |φ⟩ = |⟨ψ|φ⟩|²` (the fidelity `F(φ, ψ)`). -/
theorem expectation_projObs (φ ψ : PureState S) :
    φ.expectation (projObs ψ) = ‖inner ℂ ψ.vec φ.vec‖ ^ 2 := by
  rw [PureState.expectation_eq_re_inner]
  simp only [projObs, rankOne_apply, inner_smul_right]
  rw [← inner_conj_symm φ.vec ψ.vec, Complex.mul_conj']
  rw [← Complex.ofReal_pow]
  exact Complex.ofReal_re _

/-- A pure state has fidelity one with itself. -/
theorem expectation_projObs_self (ψ : PureState S) : ψ.expectation (projObs ψ) = 1 := by
  rw [expectation_projObs, inner_self_eq_norm_sq_to_K, ψ.normalized]
  simp

end

end QPPhotonics
