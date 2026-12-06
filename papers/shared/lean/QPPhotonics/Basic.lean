/-
QPPhotonics.Basic: linear-optical mode systems on the foundation-ax postulates.

The single-excitation sector of `n` optical modes (ports) is the quantum system `ℂⁿ`
(`AxQM.QSystem.ofModel (EuclideanSpace ℂ (Fin n))`, Postulate 1). A passive linear-optical
element (beamsplitter, MZI, mesh, cavity scattering matrix) acts on it by a unitary matrix, i.e. a
`AxQM.Evolution` (Postulate 2). Port detection is the projector observable `|j⟩⟨j|`, whose
`AxQM.PureState.expectation` is the Born probability `|ψ_j|²`.
-/
import QITFoundation.Postulates.Observable
import AxQM.Postulates.Evolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace QPPhotonics

open AxQM Matrix

noncomputable section

/-- The single-excitation sector of `n` optical modes: `ℂⁿ` (Postulate 1). -/
abbrev modeSystem (n : ℕ) : QSystem := QSystem.ofModel (EuclideanSpace ℂ (Fin n))

/-- A unitary `n × n` matrix as a Postulate-2 evolution of the `n`-mode system. -/
def toEvolution {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    Evolution (modeSystem n) where
  op := Matrix.toEuclideanCLM (𝕜 := ℂ) U
  unitary := by
    have hU' := Unitary.mem_iff.mp hU
    have e : (modeSystem n).space = EuclideanSpace ℂ (Fin n) := rfl
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · change star (Matrix.toEuclideanCLM (𝕜 := ℂ) U) * Matrix.toEuclideanCLM (𝕜 := ℂ) U = 1
      rw [← map_star, ← map_mul, hU'.1, map_one]
    · change Matrix.toEuclideanCLM (𝕜 := ℂ) U * star (Matrix.toEuclideanCLM (𝕜 := ℂ) U) = 1
      rw [← map_star, ← map_mul, hU'.2, map_one]

/-- One photon in port `k`. -/
def port {n : ℕ} (k : Fin n) : PureState (modeSystem n) where
  vec := EuclideanSpace.single k 1
  normalized := by
    change ‖(EuclideanSpace.single k (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1
    simp

/-- The amplitude vector of a pure state of the `n`-mode system, as a vector of `ℂⁿ`. -/
def amp {n : ℕ} (ψ : PureState (modeSystem n)) : EuclideanSpace ℂ (Fin n) := ψ.vec

/-- Port-`j` detector: the projector `|j⟩⟨j|` as an observable. -/
def portObs {n : ℕ} (j : Fin n) : Observable (modeSystem n) where
  op := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single j j 1)
  selfAdjoint := by
    refine (Matrix.isHermitian_iff_isSelfAdjoint.mp ?_).map Matrix.toEuclideanCLM
    simp [Matrix.IsHermitian, Matrix.conjTranspose_single]

/-- Born rule for port detection: `⟨ψ| (|j⟩⟨j|) |ψ⟩ = |ψ_j|²`. -/
theorem expectation_portObs {n : ℕ} (ψ : PureState (modeSystem n)) (j : Fin n) :
    ψ.expectation (portObs j) = ‖amp ψ j‖ ^ 2 := by
  rw [PureState.expectation_eq_re_inner]
  simp only [portObs]
  change RCLike.re (inner ℂ (amp ψ) (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single j j 1) (amp ψ))) = _
  rw [show amp ψ = WithLp.toLp 2 (WithLp.ofLp (amp ψ)) from rfl, Matrix.toEuclideanCLM_toLp,
    EuclideanSpace.inner_toLp_toLp]
  simp [Matrix.single_mulVec, dotProduct]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Function.update_of_ne hb]) (by simp)]
  simp only [Function.update_self]
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- Port probabilities of any pure state sum to one (normalization, Postulate 1). -/
theorem sum_expectation_portObs {n : ℕ} (ψ : PureState (modeSystem n)) :
    ∑ j, ψ.expectation (portObs j) = 1 := by
  simp only [expectation_portObs]
  have h : ‖amp ψ‖ = 1 := ψ.normalized
  have h2 : ‖amp ψ‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at h2
  exact h2

/-- Every output amplitude of an evolved single photon has modulus at most one. -/
theorem norm_evolvePure_apply_le_one {n : ℕ} (E : Evolution (modeSystem n))
    (ψ : PureState (modeSystem n)) (j : Fin n) : ‖amp (E.evolvePure ψ) j‖ ≤ 1 := by
  have h : ‖amp (E.evolvePure ψ)‖ = 1 := (E.evolvePure ψ).normalized
  calc ‖amp (E.evolvePure ψ) j‖ ≤ ‖amp (E.evolvePure ψ)‖ := PiLp.norm_apply_le _ j
    _ = 1 := h

/-- The evolved port-`k` photon has amplitude `U j k` in port `j` (column `k` of `U`). -/
theorem toEvolution_evolvePure_port {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (j k : Fin n) :
    amp ((toEvolution U hU).evolvePure (port k)) j = U j k := by
  change ((Matrix.toEuclideanCLM (𝕜 := ℂ) U) (EuclideanSpace.single k (1 : ℂ)) : EuclideanSpace ℂ (Fin n)) j = U j k
  simp only [EuclideanSpace.single]
  rw [Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec_single]

/-- Photon-number (energy) conservation from Postulate 2: the output port probabilities of a
unitary acting on one photon sum to one, `Σ_j |U j k|² = 1`. -/
theorem sum_normSq_column {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : Fin n) :
    ∑ j, ‖U j k‖ ^ 2 = 1 := by
  have h := sum_expectation_portObs ((toEvolution U hU).evolvePure (port k))
  rw [Finset.sum_congr rfl (fun j _ => by rw [expectation_portObs, toEvolution_evolvePure_port])] at h
  exact h

end

end QPPhotonics
