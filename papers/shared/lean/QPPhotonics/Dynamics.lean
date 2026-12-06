/-
QPPhotonics.Dynamics: the Hamiltonian propagator, now foundation-ax
`AxQM.Observable.propagator (H) (ℏ t₁ t₂) : Evolution S` (QITFoundation.Postulates.Dynamics,
foundation-ax; same signature as public AxQM `Observable.propagator`, unitarity proved there).
`propagator`, `hamEvolution_eq_propagator`, `propagator_op_eq_axqm` are re-exported; the Heisenberg
form for the propagator is stated here.
-/
import QPPhotonics.Heisenberg

namespace QPPhotonics

open AxQM Complex

export AxQM.Observable (propagator hamEvolution_eq_propagator propagator_op_eq_axqm
  propagator_self propagator_comp)

noncomputable section

variable {S : QSystem}

/-- Heisenberg / Ehrenfest equation stated for the AxQM-style propagator (`ħ = 1`, `t₁ = 0`). -/
theorem heisenberg_mean_propagator (H : Observable S) (X : S →L[ℂ] S) (ψ : PureState S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cmean ((propagator H 1 0 s).evolvePure ψ) X)
      (cmean ((propagator H 1 0 t).evolvePure ψ) (I • (H.op * X - X * H.op))) t := by
  simp only [← hamEvolution_eq_propagator]
  exact heisenberg_mean H X ψ t

end

end QPPhotonics
