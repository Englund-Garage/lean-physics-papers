/-
Target `lee_router_kernel_drift`.
Source: Y. Lee, E. Bersin, A. Dahlberg, S. Wehner, D. Englund, "A quantum router architecture for
high-fidelity entanglement flows in quantum networks", npj Quantum Inf. 8, 75 (2022), arXiv:2005.01852v3,
Supplementary Note 2. Quote: "The router architecture described in the main text has
E[Δ_{t+1} | Δ_t] = Δ_t (1 − p_distant)", for the Markov chain "Δ_{t+1} = Δ_t + B_ℓ − B_r" whose
independent binomials B_ℓ, B_r are given in Suppl. Eq. (1). Here n = m/2 is the bank size, p = p_distant.
-/

import Arxiv2005_01852.LeeRouter.Basic

open Arxiv2005_01852.LeeRouter in
/-- Suppl. Note 2: one-step drift of the router backlog, `E[Δ_{t+1} | Δ_t = d] = d (1 - p)`. -/
theorem lee_router_kernel_drift (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : ℤ) (hd : d ∈ states n) :
    ∑ e ∈ states n, kernel n p d e * (e : ℝ) = (d : ℝ) * (1 - p) := by
  exact cond_mean n p d hd
