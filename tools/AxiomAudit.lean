/-
`#paper_axiom_audit`: every constant defined in a loaded paper module (`Arxiv*`) may depend only
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Anything else fails:
`sorryAx` (sorry/admit), `Lean.ofReduceBool` and `_native.*` (native_decide / bv_decide), and any
project-local `axiom`. Also reports, per paper, the union of axioms and the declaration count so CI can
diff them against each paper's `formalization.yaml` (`tools/check_repo.py --axioms`).
-/
import Lean
import Arxiv2005_01852
import Arxiv2206_03670
import Arxiv2306_09216
open Lean Elab Command

private def banNote (a : Name) : String :=
  let s := a.toString
  if s.startsWith "sorryAx" then " (sorry/admit)"
  else if s.startsWith "Lean.ofReduceBool" || (s.splitOn "_native").length > 1 then
    " (native_decide)"
  else ""

private def paperRoot? (mod : Name) : Option String :=
  let r := mod.getRoot.toString
  if r.startsWith "Arxiv" then some r else none

private def allowedAxiom (a : Name) : Bool :=
  a == ``propext || a == ``Classical.choice || a == ``Quot.sound

elab "#paper_axiom_audit" : command => do
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut roots : Array String := #[]
  let mut counts : Array Nat := #[]
  let mut axsets : Array NameSet := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod : Name := env.header.moduleNames[idx.toNat]!
    let some root := paperRoot? mod | continue
    if n.isInternal then continue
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
    throwError "paper-axiom-audit FAILED: no Arxiv* modules loaded"
  unless bad.isEmpty do
    throwError m!"paper-axiom-audit FAILED:\n{String.intercalate "\n" bad.toList}"
  logInfo m!"paper-axiom-audit OK ({roots.size} papers)"

#paper_axiom_audit
