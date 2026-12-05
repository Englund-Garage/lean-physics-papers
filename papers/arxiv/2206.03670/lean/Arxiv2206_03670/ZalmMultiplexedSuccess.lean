/-
Target `zalm_multiplexed_success`.
Source: K. C. Chen, P. Dhara, M. Heuck, Y. Lee, W. Dai, S. Guha, D. Englund, "Zero-Added-Loss
Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks", Phys. Rev. Applied 19, 054029
(2023), doi:10.1103/PhysRevApplied.19.054029, arXiv:2206.03670v3 (equation numbers from arXiv v3).
Sec. III.B: "We find p_gen = 3.6 × 10^-4 per spectral mode. ... the number of spectral-multiplexed modes is
simply N_modes = σ_pm/γ = 10 THz/12.5 GHz = 800. The probability of successfully heralding a photonic Bell
pair per pulse across the entirety of the phase-matching bandwidth σ_pm is
p_ZALM = 1 − (1 − p_gen)^N_modes = 2.5 × 10^-1."
Zero added loss: spectral demultiplexing replaces the switch tree, so no per-switch transmission factor
multiplies 1 − (1 − p_gen)^N. Formalized: p_ZALM is a probability, never below the single-mode p_gen,
nondecreasing in the number of modes, and equals 0.2503 ∈ [1/4, 251/1000] for the paper's numbers.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Arxiv2206_03670.ZALM

/-- Heralding probability per pulse with `N` spectral modes of per-mode probability `pgen`. -/
def pZALM (pgen : ℝ) (N : ℕ) : ℝ := 1 - (1 - pgen) ^ N

end Arxiv2206_03670.ZALM

open Arxiv2206_03670.ZALM in
/-- Sec. III.B: `p_ZALM = 1 - (1 - p_gen)^N` lies in `[p_gen, 1]` for `N ≥ 1`, is monotone in `N`,
and `1 - (1 - 3.6e-4)^800 ∈ [0.25, 0.251]`. -/
theorem zalm_multiplexed_success :
    (∀ (pgen : ℝ), 0 ≤ pgen → pgen ≤ 1 → ∀ N : ℕ, 1 ≤ N →
        pgen ≤ pZALM pgen N ∧ pZALM pgen N ≤ 1 ∧ pZALM pgen N ≤ pZALM pgen (N + 1)) ∧
    (1 / 4 : ℝ) ≤ pZALM (36 / 100000) 800 ∧ pZALM (36 / 100000) 800 ≤ 251 / 1000 := by
  refine ⟨fun pgen h0 h1 N hN => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have hq0 : 0 ≤ 1 - pgen := by linarith
    have hq1 : 1 - pgen ≤ 1 := by linarith
    have : (1 - pgen) ^ N ≤ 1 - pgen := pow_le_of_le_one hq0 hq1 (by omega)
    unfold pZALM; linarith
  · have : 0 ≤ (1 - pgen) ^ N := pow_nonneg (by linarith) N
    unfold pZALM; linarith
  · have hq0 : 0 ≤ 1 - pgen := by linarith
    have hq1 : 1 - pgen ≤ 1 := by linarith
    have : (1 - pgen) ^ (N + 1) ≤ (1 - pgen) ^ N := pow_le_pow_of_le_one hq0 hq1 (by omega)
    unfold pZALM; linarith
  · unfold pZALM
    set_option exponentiation.threshold 1000 in norm_num
  · unfold pZALM
    set_option exponentiation.threshold 1000 in norm_num
