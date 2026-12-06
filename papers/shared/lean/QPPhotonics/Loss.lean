/-
QPPhotonics.Loss: the pure-loss bosonic channel of transmissivity `t`, restricted to one photon,
as a beamsplitter with a vacuum environment port (ports: signal `0`, environment `1`). The
beamsplitter is unitary, i.e. a Postulate-2 evolution, and the Born probability that the photon
survives in the signal port is `t`.
-/
import QPPhotonics.Basic

namespace QPPhotonics

open AxQM Matrix Complex

noncomputable section

/-- Beamsplitter of transmissivity `t` (signal, environment). -/
def lossBS (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt t : ℝ) : ℂ), -((Real.sqrt (1 - t) : ℝ) : ℂ);
     ((Real.sqrt (1 - t) : ℝ) : ℂ), ((Real.sqrt t : ℝ) : ℂ)]

theorem lossBS_unitary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : lossBS t ∈ unitaryGroup (Fin 2) ℂ := by
  have ht : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = t := by
    rw [← ofReal_mul, Real.mul_self_sqrt h0]
  have hs : ((Real.sqrt (1 - t) : ℝ) : ℂ) * ((Real.sqrt (1 - t) : ℝ) : ℂ) = 1 - t := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lossBS, Matrix.star_apply, ht, hs] <;> ring

/-- The pure-loss channel on one photon as a Postulate-2 evolution. -/
def lossEvolution (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Evolution (modeSystem 2) :=
  toEvolution (lossBS t) (lossBS_unitary h0 h1)

/-- Born rule: a photon sent through the pure-loss channel survives with probability `t`. -/
theorem survival_prob {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((lossEvolution t h0 h1).evolvePure (port 0)).expectation (portObs 0) = t := by
  rw [expectation_portObs, lossEvolution, toEvolution_evolvePure_port]
  simp [lossBS, Real.sq_sqrt h0]

/-- ... and is lost to the environment with probability `1 − t`. -/
theorem loss_prob {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((lossEvolution t h0 h1).evolvePure (port 0)).expectation (portObs 1) = 1 - t := by
  rw [expectation_portObs, lossEvolution, toEvolution_evolvePure_port]
  simp [lossBS, Real.sq_sqrt (show 0 ≤ 1 - t by linarith)]

end

end QPPhotonics
