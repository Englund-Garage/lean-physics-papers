/-
QPPhotonics.Cavity: a one-mode cavity side-coupled to a waveguide (coupling rate κ_c = a²) and to
an intrinsic-loss bath (κ_i = b²), as a two-port lossless scattering element.

Ports: `0` = waveguide (input and reflected/transmitted output), `1` = loss bath. With
`D = −iδ − (κ_c + κ_i)` the steady-state input–output map is
`S = 1 + (2/D) v vᵀ`, `v = (a, b)`, i.e.
`S₀₀ = (D + 2κ_c)/D`, `S₁₀ = S₀₁ = 2ab/D`, `S₁₁ = (D + 2κ_i)/D`.
`S` is unitary (because `Re D = −(a² + b²)`), so it is a Postulate-2 evolution of the
single-excitation two-mode system, and photon-number conservation `|S₀₀|² + |S₁₀|² = 1` follows
from the postulates (`QPPhotonics.sum_normSq_column`).
-/
import QPPhotonics.Basic

namespace QPPhotonics.Cavity

open Complex Matrix AxQM

noncomputable section

/-- `D = −iδ − κ` (total decay rate `κ = κ_c + κ_i`). -/
def den (δ κ : ℝ) : ℂ := -I * δ - (κ : ℂ)

/-- The cavity scattering matrix (ports: waveguide, loss bath), `κ_c = a²`, `κ_i = b²`. -/
def S (δ a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(den δ (a ^ 2 + b ^ 2) + 2 * ((a ^ 2 : ℝ) : ℂ)) / den δ (a ^ 2 + b ^ 2),
      2 * ((a * b : ℝ) : ℂ) / den δ (a ^ 2 + b ^ 2);
     2 * ((a * b : ℝ) : ℂ) / den δ (a ^ 2 + b ^ 2),
      (den δ (a ^ 2 + b ^ 2) + 2 * ((b ^ 2 : ℝ) : ℂ)) / den δ (a ^ 2 + b ^ 2)]

lemma den_ne_zero {δ κ : ℝ} (h : κ ≠ 0) : den δ κ ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp [den] at this
  exact h this

lemma den_add_conj (δ κ : ℝ) : den δ κ + starRingEnd ℂ (den δ κ) = -2 * (κ : ℂ) := by
  apply Complex.ext
  · simp [den]; ring
  · simp [den]

/-- The scattering matrix is unitary. -/
theorem S_unitary {δ a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) : S δ a b ∈ unitaryGroup (Fin 2) ℂ := by
  have hD := den_ne_zero (δ := δ) h.ne'
  have hDc : starRingEnd ℂ (den δ (a ^ 2 + b ^ 2)) ≠ 0 := (map_ne_zero _).mpr hD
  have hs : den δ (a ^ 2 + b ^ 2) + starRingEnd ℂ (den δ (a ^ 2 + b ^ 2)) =
      -2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    rw [den_add_conj]; push_cast; ring
  have hE : starRingEnd ℂ (den δ (a ^ 2 + b ^ 2)) * den δ (a ^ 2 + b ^ 2) ≠ 0 := mul_ne_zero hDc hD
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, S, Matrix.star_apply] <;>
    simp <;>
    generalize den δ (a ^ 2 + b ^ 2) = D at hD hDc hs hE ⊢ <;>
    generalize starRingEnd ℂ D = E at hD hDc hs hE ⊢ <;>
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  · rw [div_eq_one_iff_eq hE]; linear_combination (2 * (a : ℂ) ^ 2) * hs
  · rw [div_eq_zero_iff]; left; linear_combination (2 * (a : ℂ) * b) * hs
  · rw [div_eq_zero_iff]; left; linear_combination (2 * (a : ℂ) * b) * hs
  · rw [div_eq_one_iff_eq hE]; linear_combination (2 * (b : ℂ) ^ 2) * hs

/-- The cavity as a Postulate-2 evolution of the single-excitation two-port system. -/
def evolution (δ a b : ℝ) (h : 0 < a ^ 2 + b ^ 2) : Evolution (modeSystem 2) :=
  toEvolution (S δ a b) (S_unitary h)

/-- Photon-number conservation for the cavity, from Postulate 2: the reflection and loss
probabilities of an incident waveguide photon sum to one. -/
theorem refl_add_loss {δ a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    ‖S δ a b 0 0‖ ^ 2 + ‖S δ a b 1 0‖ ^ 2 = 1 := by
  have := sum_normSq_column (S δ a b) (S_unitary h) 0
  simpa [Fin.sum_univ_two] using this

/-- Born probabilities of the evolved waveguide photon are the squared scattering amplitudes. -/
theorem expectation_evolution_port {δ a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) (j : Fin 2) :
    ((evolution δ a b h).evolvePure (port 0)).expectation (portObs j) = ‖S δ a b j 0‖ ^ 2 := by
  rw [expectation_portObs, evolution, toEvolution_evolvePure_port]

end

end QPPhotonics.Cavity
