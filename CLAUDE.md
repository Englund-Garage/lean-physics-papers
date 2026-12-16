# CLAUDE.md — Englund-Garage/lean-physics-papers

## Core Principle: Trusted Computing Base (TCB) / Proof-Carrying Code

When working in `Englund-Garage/lean-physics-papers`, follow the **TCB / Proof-Carrying Code** contract codified in [`AGENTS.md`](AGENTS.md) and [`README.md`](README.md):

- **Minimal Pinned TCB:** Lean's kernel + pinned, zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`) foundations (`Physlib`, `QITFoundation` / `axiomatic-world-model`, `AxQMLib`, or Mathlib).
- **Proof-Carrying Bundled Subtypes (Gate E2):** Use `specialUnitaryGroup`-style bundled subtypes (Locked Foundation Bundles) for derived physical/engineering quantities — zero ad-hoc un-derived formula `def`s, zero dead/unconstrained fields, zero vacuous proof fields; index in `neo4j-shared` where applicable.
- **Untrusted Search, Zero-Trust Kernel Checking:** External solvers (numerical physics scripts and LLM formalization agents) operate outside the TCB; Lean's kernel verifies every witness and deliverable against the Work Contract (Gates B/D/E1/E2/F).
