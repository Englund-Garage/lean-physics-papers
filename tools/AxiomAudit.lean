/-
`#paper_axiom_audit`: each non-internal declaration in a recognized paper or shared module may depend only
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Anything else fails:
`sorryAx` (sorry/admit), `Lean.ofReduceBool` and `_native.*` (native_decide / bv_decide), and any
project-local `axiom`. The log includes declaration counts and the union of axioms for each root.

After building, run these commands from the repository root to compare each paper's axiom set
with its `formalization.yaml` (as in CI):

    lake env lean tools/AxiomAudit.lean > axiom-audit.log 2>&1
    python3 tools/check_repo.py --audit axiom-audit.log
-/
import Lean
import NatureLasers
import Arxiv2005_01852
import Arxiv2206_03670
import Arxiv2306_09216
import P2606_29687
import P2009_13029
open Lean Elab Command

private def banNote (a : Name) : String :=
  let s := a.toString
  if s.startsWith "sorryAx" then " (sorry/admit)"
  else if s.startsWith "Lean.ofReduceBool" || (s.splitOn "_native").length > 1 then
    " (native_decide)"
  else ""

/-- Paper libraries and the shared libraries they use. Upstream dependencies (Mathlib, and since
v0.2.0 foundation-ax `QITFoundation.*` and AxQMLib `AxQM.*` / `ToMathlib.*`) are not audited here:
foundation-ax runs the same three-axiom audit over `QITFoundation.*` in its own CI, and AxQMLib's
quantum postulates are Lean *structures* (`AxQM.QSystem`, `AxQM.State`, `AxQM.Evolution`,
`AxQM.Measurement`, `AxQM.Observable`), not Lean axioms. Every audited closure below includes those
upstream declarations, so an `axiom` anywhere upstream would still fail this audit. -/
private def paperRoot? (mod : Name) : Option String :=
  let r := mod.getRoot.toString
  if r.startsWith "Arxiv" || r == "NatureLasers" then some r
  else if r == "P2606_29687" then some "Arxiv2606_29687"
  else if r == "P2009_13029" then some "Arxiv2009_13029"
  else if r == "QPPhotonics" || r == "QuantumOptimization" then some r
  else none

private def allowedAxiom (a : Name) : Bool :=
  a == ``propext || a == ``Classical.choice || a == ``Quot.sound

elab "#paper_axiom_audit" : command => do
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut roots : Array String := #[]
  let mut counts : Array Nat := #[]
  let mut axsets : Array NameSet := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod : Name := env.header.moduleNames[idx.toNat]!
      if let some root := paperRoot? mod then
        unless n.isInternal do
          match ci with
          | .axiomInfo _ => bad := bad.push s!"{n} is a project-local axiom"
          | _ => pure ()
          let axs : Array Name ← collectAxioms n
          let j : Nat := match roots.idxOf? root with
            | some k => k
            | none => roots.size
          if j == roots.size then
            roots := roots.push root
            counts := counts.push (0 : Nat)
            axsets := axsets.push ({} : NameSet)
          counts := counts.set! j (counts[j]! + (1 : Nat))
          let mut st : NameSet := axsets[j]!
          for a in axs do
            st := st.insert a
            unless allowedAxiom a do
              bad := bad.push s!"{n} uses {a}{banNote a}"
          axsets := axsets.set! j st
  for k in [0:roots.size] do
    let names : Array String := (axsets[k]!.toArray.map toString).qsort (fun x y => x < y)
    logInfo m!"AUDIT {roots[k]!} decls={counts[k]!} axioms=[{String.intercalate "," names.toList}]"
  if roots.isEmpty then
    throwError "paper-axiom-audit FAILED: no paper modules loaded"
  unless bad.isEmpty do
    throwError m!"paper-axiom-audit FAILED:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"paper-axiom-audit OK ({roots.size} papers)"

#paper_axiom_audit
