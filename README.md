# Lean Physics Papers


## Governing Principle: Trusted Computing Base (TCB) / Proof-Carrying Code

This repository (Downstream PCC Science (arXiv Physics Paper Formalizations)) applies the **Trusted Computing Base (TCB) / Proof-Carrying Code** governing principle to formal science and engineering:

- **Minimal Pinned TCB:** Only Lean's kernel plus pinned, zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`) foundational libraries (`Physlib`, `QITFoundation` / `axiomatic-world-model`, `AxQMLib`, or Mathlib as applicable) are trusted.
- **Proof-Carrying Bundled Subtypes (Locked Foundation Bundles — Gate E2):** Derived physical and engineering quantities must be bundled inside Lean `structure`s/`Subtype`s together with their derivation proofs from the TCB (the Mathlib `specialUnitaryGroup` pattern — zero ad-hoc un-derived formula `def`s, zero dead/unconstrained value fields, zero vacuous proof fields) and indexed in `neo4j-shared` where applicable.
- **Untrusted Search, Zero-Trust Kernel Checking:** External solvers (numerical physics scripts and LLM formalization agents) sit outside the TCB; Lean's kernel independently verifies every deliverable and witness against the negotiated Work Contract (Gates B/D/E1/E2/F).

Dirk Englund's collection of **Lean 4–formalized physics papers**: machine-checked
formalizations of results from his arXiv-posted papers, built on
[Mathlib](https://github.com/leanprover-community/mathlib4), and, for the quantum papers, on
[`foundation-ax`](https://github.com/Englund-Garage/foundation-ax) / AxQMLib (quantum postulates as Lean structures).

This collection is a companion to the forthcoming publication on the Lean formalization of
Wilde's *Quantum Information Theory* (the `wilde-qit` project), and follows the per-paper layout of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers).

## Papers

| arXiv | Paper | Lean library | Status | Axioms |
|---|---|---|---|---|
| [2005.01852](https://arxiv.org/abs/2005.01852) | Lee, Bersin, Dahlberg, Wehner, Englund, *A Quantum Router Architecture for High-Fidelity Entanglement Flows in Quantum Networks* (npj QI 2022) | `Arxiv2005_01852` | 3 target results formalized, 0 sorry | standard 3 |
| [2206.03670](https://arxiv.org/abs/2206.03670) | Chen, Dhara, Heuck, Lee, Dai, Guha, Englund, *Zero-Added-Loss Entangled-Photon Multiplexing for Ground- and Space-Based Quantum Networks* (PR Applied 2023) | `Arxiv2206_03670` | 5 target results formalized, 0 sorry | standard 3 |
| [2306.09216](https://arxiv.org/abs/2306.09216) | Choi, Davis, Iñesta, Englund, *Scalable Quantum Networks: Congestion-Free Hierarchical Entanglement Routing with Error Correction* | `Arxiv2306_09216` | 18 of 21 claims formalized; claims 17, 18 **partial**; claim 21 **not formalizable** (simulation data); 0 sorry | standard 3 |
| [2606.29687](https://arxiv.org/abs/2606.29687) | Kol, Ben-Shahar, Sulimany, Englund, *A Machine-Verified Proof of a Quantum-Optimization Conjecture* | `Arxiv2606_29687` | FGG conjecture proved (`fgg_conjecture`); spectrum normalization **partial**; 0 sorry | standard 3 |
| [2009.13029](https://arxiv.org/abs/2009.13029) | Ateshian, Choi, Heuck, Englund, *Terahertz Light Sources by Electronic-Oscillator-Driven Second Harmonic Generation in Extreme-Confinement Cavities* | `Arxiv2009_13029` | headline η_SHG proved; 2 equations **false as printed**; 0 sorry | standard 3 |

"Standard 3" = `propext`, `Classical.choice`, `Quot.sound`. Each paper directory
(`papers/arxiv/<id>/`) has a `formalization.yaml` (formal-papers v0.4 style: sources, toolchain,
axiom closure, sorry count, claim-by-claim status), a `README.md` with formalization notes, and the
Lean sources under `lean/`.

## Rules (enforced in CI)

- Toolchain: Lean `v4.36.0`, Mathlib `8b36beaa` (the pin of AxQMLib, via `foundation-ax`).
- Every declaration depends only on `propext`, `Classical.choice`, `Quot.sound`
  (`tools/AxiomAudit.lean`).
- No `sorry`/`admit`, no `native_decide`, no project-local `axiom`/`opaque`/`@[extern]`.
- Imports: Lean core, Mathlib, `QITFoundation` (`foundation-ax`), `AxQM`/`ToMathlib` (AxQMLib), the shared `QPPhotonics` / `QuantumOptimization` libraries, and the paper's own library only (`tools/check_repo.py`). The quantum postulates are Lean structures (`AxQM.QSystem`, `AxQM.Evolution`, ...), not `axiom`s, so the axiom audit stays at the standard three.
- Only arXiv-posted papers are included.

## Build and check

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # if elan is not installed
lake exe cache get
lake build
lake env lean tools/AxiomAudit.lean        # per-paper axiom closure
python3 tools/check_repo.py --audit <(lake env lean tools/AxiomAudit.lean 2>&1)
```

## Caveats

These formalizations were drafted with AI agents under human direction and are checked by the Lean
kernel. Kernel checking guarantees the proofs, not the statements: definitions and theorem
statements can specialize, simplify or diverge from the informal paper. The claim tables and
formalization notes in each paper's README record known divergences and paper findings (for example,
an equation that holds only as an upper bound as printed). Please file an issue if you find a
misstatement.

## Vendored code

`papers/shared/lean/QuantumOptimization` is vendored from
[urikol/QuantumOptimization](https://github.com/urikol/QuantumOptimization) (Apache-2.0; license and
citation in `papers/shared/vendor-notes/`), ported to Lean v4.36.0. `papers/shared/lean/QPPhotonics` is a
small shared photonics layer on top of `foundation-ax`, used by the THz SHG paper.

## License

Lean code and documentation: Apache-2.0 (see `LICENSE`). The source papers keep their own licenses
(listed per paper); paper text is not redistributed beyond short quotations in comments.
