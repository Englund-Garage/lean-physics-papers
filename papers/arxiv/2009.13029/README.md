# Terahertz Light Sources by Electronic-Oscillator-Driven Second Harmonic Generation in Extreme-Confinement Cavities (`arxiv-2009.13029`)

Lean 4 formalization of the coupled-mode theory (CMT) behind the headline result of:

> Lamia Ateshian, Hyeongrak Choi, Mikkel Heuck, Dirk Englund, *Terahertz Light Sources by Electronic-Oscillator-Driven Second Harmonic Generation in Extreme-Confinement Cavities*, [arXiv:2009.13029v4](https://arxiv.org/abs/2009.13029v4) (2020).

Lean library: `Arxiv2009_13029` (sources in `lean/`, module root `P2009_13029`). The full claim-by-claim table is in [`LEDGER.md`](LEDGER.md).

## Main results

- `PSHG_eq_alpha`, `ηSHG_eq`: the non-depleted SHG output power `P_SHG` and the conversion efficiency `η_SHG = 64/(ħω_a⁴) |g|² Q_a² Q_b η_c` (main Eq. (1), SI (S7)–(S10)).
- `PSHG_le_resonant`: the output is maximized at `δ_a = δ_b = 0`.
- `crit_a`, `crit_b`: critical coupling maximizes the non-depleted efficiency.
- `ηSHG_scale`: `η_SHG ∝ ω_a²` under the paper's implicit assumptions (conditional).
- A quantum layer on a truncated Fock space (shared library `QPPhotonics`, built on `foundation-ax`): Hamiltonian Hermiticity, exact commutators, Heisenberg equations from Postulate 2, Manley–Rowe energy conservation, cavity input–output as a unitary two-port.

## Paper findings

Two statements are false as printed (details and Lean counterexamples in `LEDGER.md`):

1. SI (S6): the pump steady state `α_a = i√(2κ_ca) ε_p / (−iδ_a − κ_a)` has the wrong overall sign relative to Eq. (1) drive phase (equivalent under `ε_p ↦ −ε_p`; powers unchanged).
2. SI (S5c): the reflected-pump relation uses a phase convention inconsistent with (S5a).

Neither affects the headline `η_SHG`, which depends only on `|α_a|`.

## Claims

| Lean declaration / module | Claim | Status |
|---|---|---|
| `PSHG_eq_alpha`, `ηSHG_eq` | (S7), Eq. (1) | formalized |
| `PSHG_le_resonant` | maximum at resonance | formalized |
| `crit_a`, `crit_b` | critical coupling | formalized |
| `ηSHG_scale` | `η_SHG ∝ ω_a²` | conditional (fixed `χ_eff`, `β̃`, `n_a`, Q's, `η_c`) |
| (none) | (S6), (S5c) as printed | false as printed |
| (none) | (S4) Langevin damping and noise | not formalized (bath is a named hypothesis) |

## Axioms

Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (checked in CI by `tools/AxiomAudit.lean`). No `sorry`, no `native_decide`, no project-local axioms.

## Formalization Notes

- Finite-dimensional Fock truncation: exact CCR is impossible, so `[a, a†] = 1` holds only below the cutoff (`QPPhotonics.Fock.ccr_trunc`, `no_ccr_finiteDim`).
- The `Q ↔ κ` conventions used in (S8)–(S10) are named explicitly in the Lean statements.

## Source & Attribution

- Source paper license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/). The paper text is not redistributed here; Lean comments quote short excerpts for traceability.
- The Lean code is an independent formal restatement; statements may specialize or simplify the informal results. Check definitions before relying on them.
