# Port notes

**v4.36.0 (this release).** The vendored `QuantumOptimization` tree and the paper layers build on Lean
v4.36.0 / Mathlib `8b36beaa` (the pin of AxQMLib, via foundation-ax). Edits are proof-script
maintenance only, no statement changes: Mathlib renames (`integral_finset_sum` → `integral_finsetSum`,
`finset_sum_coeff` → `finsetSum_coeff`, `eval_finset_sum` → `eval_finsetSum`), `congr 1` on scalar
multiplications replaced by `congrArg₂ (· • ·)` (whnf timeouts), explicit implicit binders where
`autoImplicit` is off, and `change`/helper lemmas where AxQMLib's `QSystem.ofModel` space is not
unfolded at implicit transparency. The axiom audit is unchanged (standard three axioms only).

The notes below record the earlier v4.28 → v4.35 port.

# Port notes: urikol/QuantumOptimization @ 2f92a179 → Lean v4.35.0 / Mathlib v4.35.0

Upstream: Lean v4.28, about 32k lines in 74 files, sorry-free and axiom-clean upstream.
Target: the earlier shared pin (Lean v4.35.0 + Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`).
Result: all 74 upstream modules build on the pin; `tools/AxiomAudit.lean` sweeps every project declaration
(1859) and finds the closure ⊆ {propext, Classical.choice, Quot.sound}, 0 axioms, 0 sorry.

17 files changed. Full diff: `vendor-notes/port-v4.28-to-v4.35.diff` (the vendor PR shows it as a
separate commit on top of the pristine upstream copy). No statement was changed; every edit is
proof-script maintenance.

| File | Edit | Reason |
|---|---|---|
| UpperBound/ReducedChain.lean | `private` removed from `chainPairInteraction_isHermitian` | reused by the paper layer (`costHamiltonian_isHermitian`); private names are module-mangled in v4.35 |
| Achievability/RootSplit.lean | `hRC'` proved by `convert hRC using 2` then `first \| exact Iff.rfl \| simp [AxisP]` | `rw` motive no longer type-correct under v4.35 transparency |
| Quantum/TensorProducts/PartialTrace.lean | trailing `rfl` (l. 64) deleted | goal already closed by `simp` in v4.35 |
| UpperBound/ABCInvariance.lean:576, LightCone/StateInvariance.lean:256 | `simp only at hkey` → `try simp only at hkey` | `simp` made no progress (already normal) |
| LightCone/FGGClosure.lean:1687 | zero case: `first \| exact hO \| simpa [expand_by_n, qaoaConjugate] using hO` | unfolding behaviour changed |
| JordanWigner/Transformation/HamiltonianImage, MomentumModes/ParityIdentity, PseudospinDynamics/Dynamics, LightCone/{WindowBlock,NoncommProdBlock,CanonicalMatching}, Achievability/BlochBridge, Decomposition/{Preservation,ExpReduction} | file-local `set_option backward.isDefEq.respectTransparency false` and `set_option backward.isDefEq.respectTransparency.types false` (inserted by `tools/addopt.py`) | v4.35 "rewrite failed … not type-correct under implicit transparency"; the same compatibility switches the AxQM v4.35 port uses. Setting them globally broke other files, so they are per-file |
| Achievability/ComplementRoots.lean | `import Mathlib.Analysis.Complex.Polynomial.Basic`; two `simpa using Nat.succ_le_of_lt (Multiset.count_pos.mpr …)` calls wrapped | import split in Mathlib; `simpa` normal form changed |
| Achievability/Factorization.lean | l. 98 `try simp only at hcoeff`; `map_zero` → `map_zero (starRingEnd ℂ)` in the coefficient lemma | simp no-progress; elaboration of `map_zero` needs the explicit hom |

Lake notes (v4.35): per-library options go through `moreLeanArgs` (`leanOptions` on a `lean_lib` were not
applied); the upstream library builds with `-DautoImplicit=true` (upstream default), the paper libraries
with `-DautoImplicit=false`. A global `-DmaxSynthPendingDepth=3` broke instance synthesis and is not used.
