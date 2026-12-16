# AGENTS.md — Englund-Garage/lean-physics-papers

## Core Governing Principle: Trusted Computing Base (TCB) / Proof-Carrying Code

Every agent and contributor working in `Englund-Garage/lean-physics-papers` (Downstream PCC Science (arXiv Physics Paper Formalizations)) MUST enforce the **3-layer Locked-Bundle TCB / Proof-Carrying Code** contract:

1. **Minimal Pinned TCB:** Trust only Lean 4's kernel plus pinned (`lean-toolchain` + `lake-manifest.json`), zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`) foundational libraries (`Physlib`, `QITFoundation` / `axiomatic-world-model`, `AxQMLib`, or Mathlib).
2. **Proof-Carrying Bundled Subtypes (Locked Foundation Bundles — Gate E2):** Never define derived physical or engineering formulas as bare un-derived `def`s. Bundle derived quantities inside Lean `structure`s/`Subtype`s together with their derivation proofs from the TCB (`specialUnitaryGroup` pattern — zero dead/unconstrained value fields, zero vacuous proof fields), export scalars as thin projections, and index locked bundles in `neo4j-shared` where applicable.
3. **Untrusted Search, Zero-Trust Kernel Checking:** External solvers (numerical physics scripts and LLM formalization agents) sit outside the TCB; Lean's kernel independently verifies every deliverable/witness (including non-vacuity satisfiability and falsification checks) against the negotiated Work Contract (Gates B/D/E1/E2/F).
