> **foundation-ax dependency:** `QPPhotonics.Fock`, `QPPhotonics.Heisenberg` and `QPPhotonics.Dynamics` re-export foundation-ax `AxQM.Bosonic` (`QITFoundation.Bosonic.Truncated`) and `AxQM.Observable.{generator, hamEvolution, propagator, heisenberg_mean}` / `PureState.cmean` (`QITFoundation.Postulates.Dynamics`), on AxQMLib. There are no local copies; the statements and statuses below are unchanged.

# Claim ledger: arXiv:2009.13029, "Terahertz light sources by electronic-oscillator-driven second harmonic generation in extreme-confinement cavities"

Source: original arXiv PDF (main text pp. 1–7, Supplemental Information pp. 8–17). Equation numbers
written `(S…)` below and in the Lean docstrings refer to the **Supplemental Information** numbering
(printed there as (1)–(10), (5a)–(5d)); main-text equations are written "main Eq. (n)".

**Quantum layer starts from the operator Hamiltonian, SI Eq. (1)** (Dirk, Nov 30 3:08 PM ET; no
Mathlib-only exemption). Chain of named lemmas, `P2009_13029/{Hamiltonian,MeanField}.lean` on
`QPPhotonics/{Fock,Heisenberg,Dynamics}.lean`:

```
(1) modes + CCR   QPPhotonics.Fock.ccr_trunc ([a,a†] = 1 − (N+1)|N⟩⟨N|), ann_mul_cre, cre_mul_ann,
                  comm_ann_num, comm_num_cre, comm_ann_cre_sq, topProj_mul_ann, cre_mul_topProj,
                  no_ccr_finiteDim (why truncation is unavoidable)   ← `AxQM.Bosonic.ann`
                  Ham.ccr_a, Ham.ccr_b, Ham.comm_a_b, Ham.comm_a_bdag  (a = ann⊗1, b = 1⊗ann)
(2) Hamiltonian   Ham.Hm (SI Eq. 1, tensor form) = Ham.Hm_eq_modes (in a, a†, b, b†);
                  Ham.Hm_isHermitian → Ham.Hobs : AxQM.Observable
(3) Heisenberg    QPPhotonics.hamEvolution / QPPhotonics.propagator H ħ t₁ t₂ = exp(−i(t₂−t₁)H/ħ)
                  : AxQM.Evolution (unitarity proved, AxQM-compatible signature);
                  QPPhotonics.heisenberg_mean: d⟨X⟩/dt = ⟨i[H,X]⟩ (derived from Postulate 2);
                  Ham.comm_a_H, Ham.comm_b_H (exact, truncation defects defA/defB kept);
                  Ham.heis_matrix → Ham.heisenberg_a, Ham.heisenberg_b
(4) input–output  Ham.εOutH (ε_out = ε_p − i√(2κa^c)α_a, Eq. 1 phase) = −εOut(−ε_p) (Ham.εOutH_eq);
                  Ham.power_balance_hamiltonian ← power_balance_from_postulates (unitary cavity S)
(5) mean field    Ham.cmean_conjTranspose; Ham.heisenberg_a_meanField, Ham.heisenberg_b_meanField
                  (closure hypotheses explicit); Ham.langevinA_eq_rhsA, Ham.langevinB_eq_rhsB,
                  Ham.langevinA0_eq_rhsA0, Ham.stationary_S5 → (S5a,b);
                  Ham.PSHG_from_hamiltonian, Ham.PSHG_from_state → PSHG_eq_Pp (S7) → ηSHG_eq (S9/S10)
    extra         Ham.comm_NMR_H, Ham.manleyRowe_quantum (⟨a†a + 2b†b⟩ conserved, exact);
                  Ham.drive_phase_eq1_vs_S5a, Ham.printedS6_is_eq1_steady (phase findings)
```

**Truncation (stated explicitly).** Each mode is the Fock space truncated at `Na` (`Nb`) photons,
`span{|0⟩,…,|N⟩}` (dimension N+1), with `a = ann N` from foundation-ax (`AxQM.Bosonic`). No finite-dimensional
operators satisfy `[a,a†] = 1` (`no_ccr_finiteDim`). The CCR holds **exactly only below the cutoff**:
`[a,a†] = 1 − (N+1)|N⟩⟨N|` (`ccr_trunc`), i.e. `[a,a†]` acts as `1` on `span{|0⟩,…,|N−1⟩}`. The
number commutators `[a, a†a] = a`, `[a†a, a†] = a†` are exact at every cutoff. The Heisenberg equations
for `a`, `b` carry the explicit defects `defA`, `defB` (supported on the top Fock level); the mean-field
step assumes their means vanish (negligible top-level population).

**Not derived (CONDITIONAL hypotheses, named in the Lean statements).**
- Langevin damping `−κ⟨a⟩` and noise: **UNDER-SPEC** here. The system–bath (waveguide continuum)
  input–output model is not formalized (no discretized port modes yet); damping enters as the
  hypothesis that the open-system drift is the Hamiltonian drift minus `κ⟨·⟩`. Noise operators have
  zero mean for coherent/vacuum inputs and do not enter the mean equations.
- Coherent-state factorization `⟨a†b⟩ = ⟨a†⟩⟨b⟩`, `⟨a²⟩ = ⟨a⟩²` (exact for coherent product states
  of the untruncated modes; an approximation under truncation).
- The paper's undepleted-pump step for (S7).

**foundation-ax provenance.** All `AxQM.*` leaves are AxQMLib postulate structures or foundation-ax (`QITFoundation.*`) declarations; the Lean axiom closure stays at the standard three.

The earlier linear-cavity layer (`P2009_13029/Quantum.lean`, `QPPhotonics/{Basic,Cavity}.lean`)
stays: cavity scattering matrix `S = 1 + (2/D)vvᵀ` unitary → `AxQM.Evolution`, Born port
probabilities, corrected (S5c) power balance (`power_balance_from_postulates`), ηSHG_traced.

Toolchain: Lean v4.36.0, Mathlib `8b36beaa`, foundation-ax v0.2.0. Axiom audit:
`tools/AxiomAudit.lean` (gate: 81 theorems; library sweep: 1983 declarations).
Totals: see RECEIPT.md; 0 sorry/admit/axiom/native_decide/opaque/implemented_by; every `#print axioms`
is exactly `[propext, Classical.choice, Quot.sound]` (machine-gated).

Status key:
- **PROVED**: holds exactly as stated.
- **CONDITIONAL**: proved under a hypothesis the paper leaves unstated, with the hypothesis named.
- **FALSE-AS-PRINTED**: the literal statement is wrong (Lean counterexample or Lean fact).
- **UNDER-SPEC**: the paper does not define enough to state the claim.
- **EMPIRICAL**: not formalizable.

| # | Paper claim (anchor) | Status | Lean |
|---|---|---|---|
| 1 | SI Eq. (1) operator Hamiltonian; (S4) Heisenberg–Langevin equations; c-number replacement for strong coherent states (Suppl. p. 8) | **PROVED** (Hamiltonian part, on a truncated Fock space): H Hermitian; `[a,H]`, `[b,H]` exact; Heisenberg equations from Postulate 2. **CONDITIONAL** (mean-field part): closure + vanishing defect means ⇒ closed drift; **UNDER-SPEC**: Langevin damping/noise (bath not formalized; damping is a named hypothesis). Notation: (S4) writes the decay as κ_ca, κ_cb while (S5a,b) use total κ_a, κ_b (text: total rates introduced only in Eq. (5)) | `Ham.Hm_isHermitian`, `Ham.comm_a_H`, `Ham.comm_b_H`, `Ham.heisenberg_a`, `Ham.heisenberg_b`, `Ham.heisenberg_{a,b}_meanField`, `Ham.langevin*_eq_rhs*` |
| 1a | Bosonic modes with [a,a†]=[b,b†]=1, [a,b]=[a,b†]=0 (implicit in SI Eq. 1) | **PROVED with stated truncation**: [a,b]=[a,b†]=0 exactly; [a,a†] = 1 − (N+1)|N⟩⟨N| (exact below the cutoff); exact CCR impossible in finite dimension | `QPPhotonics.Fock.ccr_trunc`, `no_ccr_finiteDim`, `Ham.ccr_a`, `Ham.ccr_b`, `Ham.comm_a_b`, `Ham.comm_a_bdag` |
| 1b | SI Eq. (1) drive phase vs (S5a) | **FALSE-AS-PRINTED (phase)**: Eq. (1) gives the mean drive −i√(2κ_ca)ε_p, (S5a) prints +i√(2κ_ca)ε_p; equivalent under ε_p ↦ −ε_p (global input phase, powers unchanged). The printed (S6) is exactly the Eq. (1) steady state | `Ham.drive_phase_eq1_vs_S5a`, `Ham.langevinA_eq_rhsA`, `Ham.printedS6_is_eq1_steady` |
| 2 | (S5a)–(S5d) c-number CMT and input–output relations (Suppl. p. 9) | definitions | `rhsA`, `rhsA0`, `rhsB`, `εSHG`, `εOutPrinted`, `εOut` |
| 3 | (S6), α_a = i√(2κ_ca) ε_p /(−iδ_a − κ_a): non-depleted steady state of (S5a) | **FALSE-AS-PRINTED** (overall sign). The steady state is α_a = −i√(2κ_ca) ε_p /(−iδ_a − κ_a); the printed root is not a steady state unless ε_p = 0. Harmless downstream: only |α_a| enters (S7)–(S10). The printed root IS the steady state of the SI Eq. (1) mean field (row 1b), so the inconsistency is (S5a)'s drive phase vs Eq. (1)/(S6) | `steadyA_iff`, `printedS6_not_steady` |
| 4 | (S6), α_b = i g* α_a² /(−iδ_b − κ_b): steady state of (S5b) | **PROVED** (exact; no approximation needed) | `steadyB_iff` |
| 5 | |α_a|² = 2κ_ca|ε_p|²/(δ_a² + κ_a²) (used in (S7)) | **PROVED** (needs κ_a ≠ 0, κ_ca ≥ 0); also on the postulate trace from the Born loss probability (needs κ_ca < κ_a) | `normSq_αa`, `normSq_αa_traced`, `loss_power_eq_born` |
| 6 | (S7) first equality: P_SHG = ħω_b · 2|g|²κ_cb/(δ_b²+κ_b²) · |α_a|⁴ | **PROVED** | `PSHG_eq_alpha` |
| 7 | (S7) final form: P_SHG = ħω_b 2|g|²κ_cb 4κ_ca² P_p² /((δ_b²+κ_b²)(δ_a²+κ_a²)² ħ²ω_a²) | **PROVED** (needs ħ, ω_a, κ_a, κ_b ≠ 0); postulate-traced versions `PSHG_traced` (κ_ca < κ_a) and `Ham.PSHG_from_state` (from a state evolving under SI Eq. (1); CONDITIONAL on closure, Langevin stationarity, undepleted pump) | `PSHG_eq_Pp`, `PSHG`, `PSHG_traced`, `Ham.PSHG_from_hamiltonian`, `Ham.PSHG_from_state` |
| 8 | "The output power is maximized when δ_a = δ_b = 0" (S7 → S8) | **PROVED** | `PSHG_le_resonant` |
| 9 | (S8)/(S9): P_SHG = 64/(ħω_a⁴)|g|²Q_a²Q_b η_c P_p², with Q = ω/(2κ), Q^c = ω/(2κ^c) | **CONDITIONAL**: holds with the Q ↔ κ conventions named here (not restated in the paper) and **without** assuming ω_b = 2ω_a | `PSHG_resonant_Q` |
| 10 | (S9)/(S10) and main Eq. (1): η_SHG ≡ P_SHG/P_p² = 64/(ħω_a⁴)|g|²Q_a²Q_bη_c, η_c = (Q_a/Q^c_a)²(Q_b/Q^c_b) | **PROVED** (same conventions as row 9); on the postulate trace as `ηSHG_traced` (physical P_SHG/P_p² with |α_a|² from the Born loss probability; needs Q_a < Q^c_a) | `ηSHG`, `ηSHG_eq`, `ηSHG_traced` (frozen statements in `QPAudit/P2009.lean`) |
| 11 | "Non-depleted conversion efficiency is maximized when κ^c_{a(b)} = κ^m + κ^r" (critical coupling; Suppl. p. 9) | **PROVED** for each mode factor separately (κ^c/κ² for b, (κ^c)²/κ⁴ for a) | `crit_b`, `crit_a` |
| 12 | Main Eq. (2) / (S2): g = χ_eff √(ħω_a²ω_b/ε₀) β̃ /√((λ_a/n_a)³) | definition | `gCoupling` |
| 13 | "Considering ω_b, 1/λ_a ∝ ω_a, g ∝ ω_a³, and thus η_SHG ∝ ω_a²" (main p. 2) | **CONDITIONAL**: holds at fixed χ_eff, β̃, n_a, Q's and η_c (the paper's implicit assumptions, named here) | `gCoupling_scale`, `gCoupling_scale_freq`, `ηSHG_scale` |
| 14a | Cavity input–output = unitary 2-port scattering; reflection + loss probabilities sum to 1 (implicit in (S4)/(S5)) | **PROVED** from the postulates | `QPPhotonics.Cavity.S_unitary`, `refl_add_loss`, `expectation_evolution_port`, `cavityEvolution`, `reflected_power_eq_born`, `loss_power_eq_born` |
| 14 | Energy conservation of the lossless, undriven CMT (implicit in (S5a,b)) | **PROVED** (Manley–Rowe: |α_a|² + 2|α_b|² conserved), classically and **quantum-mechanically**: [a†a + 2b†b, H] = 0 with drives off, so ⟨a†a + 2b†b⟩ is conserved under Postulate 2, exactly at every cutoff | `manleyRowe`, `Ham.comm_NMR_H`, `Ham.manleyRowe_quantum` |
| 15 | (S5c) ε_out = ε_p − √(2κ_ca) α_a (reflected pump) | **FALSE-AS-PRINTED** (phase convention inconsistent with the +i√(2κ_ca)ε_p drive in (S5a)): at resonance in the non-depleted steady state it gives |ε_out|² = |ε_p|²(1 + (2κ_ca/κ_a)²) > |ε_p|² (Lean proves the strict inequality, via that identity), i.e. a passive cavity would reflect more power than is incident. The consistent relation is ε_out = ε_p + i√(2κ_ca)α_a (CMT phase) ≡ ε_out = ε_p − i√(2κ_ca)α_a in the SI Eq. (1) phase (`Ham.εOutH`, `Ham.εOutH_eq`, `Ham.power_balance_hamiltonian`), for which the exact (depleted-pump) photon balance |ε_p|² − |ε_out|² = 2(κ_a − κ_ca)|α_a|² + 4κ_b|α_b|² holds, using (S5d)'s |ε_SHG|² = 2κ_cb|α_b|² for the SH part | `printedS5c_reflects_more`, `εOut`, `photon_balance` |
| 16 | Depleted-pump (absolute) conversion efficiency from numerical solution of (S5) (Suppl. p. 9, Fig. 4) | **EMPIRICAL** (numerics) | — |
| 17 | Material χ(2) models (Faust–Henry, Miller's rule extension), n, α data (main pp. 2–3, Suppl. §II) | **EMPIRICAL** | — |
| 18 | Predicted efficiencies > 10³ %/W; bridging the THz gap with 1 W input; cavity Q/V designs (abstract, Figs. 3–4) | **EMPIRICAL** | — |

Paper errors found: **2** (rows 3 and 15) plus the Eq. (1)/(S5a) drive-phase mismatch that explains row 3 (row 1b), and one notational inconsistency (row 1: κ_c vs κ in (S4) vs (S5)).
None changes the paper's headline efficiency formula (S9)/(S10), which is proved (rows 9–10).

## Classical (c-number) vs quantum statements (Dirk's question, answered per theorem)

Dirk suspected none of the earlier formal statements require QM. **Confirmed for all 20 `CMT.lean`
theorems**: they are statements about complex numbers/reals (c-number ODE right-hand sides, algebra),
with no Hilbert space, operator or postulate in statement or proof (trace-deps: no foundation-ax leaf).
The 13 `Quantum.lean` results do use the foundation-ax postulates, but only through the unitarity of a
2×2 scattering matrix and Born port probabilities; their **content is classically valid** (a lossless
classical linear 2-port is also unitary), so the postulates are used, not needed. Genuinely quantum
(operators, CCR, Heisenberg dynamics) are the new `Hamiltonian.lean`/`MeanField.lean` statements.

| Theorem | Module | Statement is about | Needs QM? |
|---|---|---|---|
| denom_ne_zero, normSq_denom, normSq_ofReal_sqrt | CMT | complex arithmetic | no (c-number) |
| steadyA_iff, printedS6_not_steady, steadyB_iff, normSq_αa | CMT | c-number steady states of (S5) | no (c-number) |
| PSHG_eq_alpha, PSHG_eq_Pp, PSHG_le_resonant, PSHG_resonant_Q, ηSHG_eq | CMT | c-number power formulas | no (c-number) |
| crit_b, crit_a | CMT | real inequalities | no (c-number) |
| gCoupling_scale, gCoupling_scale_freq, ηSHG_scale | CMT | real scaling | no (c-number) |
| manleyRowe, photon_balance, printedS5c_reflects_more | CMT | c-number ODE invariants / power | no (c-number) |
| sq_add_sq_rates, den_rates, sqrt_two_mul_sqrt_two_mul, normSq_S10 | Quantum | algebra | no (c-number) |
| εOut_eq_S, lossAmp_eq_S | Quantum | amplitudes = S·ε_p (matrix algebra) | no (c-number) |
| power_balance_from_postulates, reflected_power_eq_born, loss_power_eq_born, normSq_αa_traced, PSHG_traced, ηSHG_traced, printedS5c_not_evolution | Quantum | postulate objects (Evolution, PureState, Born expectation) of a unitary 2-port | uses postulates; content classically valid (classical lossless network) |
| QPPhotonics.Fock.ccr_trunc, comm_* , no_ccr_finiteDim; Ham.ccr_a/b, comm_a_b, comm_a_bdag | Fock / Hamiltonian | bosonic operator algebra | **yes** (CCR) |
| Ham.Hm_isHermitian, Hobs, comm_a_H, comm_b_H | Hamiltonian | SI Eq. (1) as an operator | **yes** |
| QPPhotonics.heisenberg_mean, propagator; Ham.heisenberg_a/b | Heisenberg / Hamiltonian | Postulate-2 dynamics of operator means | **yes** |
| Ham.heisenberg_a/b_meanField, cmean_conjTranspose, PSHG_from_state, manleyRowe_quantum, comm_NMR_H | MeanField | quantum means → c-number limit | **yes** (closure hypotheses explicit) |
| Ham.langevin*_eq_rhs*, stationary_S5, PSHG_from_hamiltonian, εOutH_eq, power_balance_hamiltonian, drive_phase_eq1_vs_S5a, printedS6_is_eq1_steady | MeanField | algebraic links of drifts to (S5)/(S7) | no by themselves (c-number links; `power_balance_hamiltonian` inherits the postulate trace) |
