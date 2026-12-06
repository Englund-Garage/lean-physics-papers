/-
QPPhotonics.Fock: a bosonic mode truncated at `N` photons (Fock space `span{|0⟩,…,|N⟩}`), now taken
from foundation-ax `QITFoundation.Bosonic.Truncated` , whose annihilation
operator is `AxQM.Bosonic.ann`. The definitions and theorems below
are re-exported from `AxQM.Bosonic` (no local copies); only `comm_ann_cre_sq` is local.

TRUNCATION (stated explicitly): no pair of operators on a finite-dimensional space satisfies the
canonical commutation relation `[a, a†] = 1` (`no_ccr_finiteDim`, trace argument). On the truncated
space the CCR holds with a defect supported on the top Fock level:
`[a, a†] = 1 − (N + 1)·|N⟩⟨N|` (`ccr_trunc`), i.e. exactly below the cutoff (`ccr_trunc_sector`).
The number-operator commutators `[a, a†a] = a`, `[a†a, a†] = a†` hold exactly.
-/
import QPPhotonics.Basic
import QITFoundation.Bosonic.Truncated

namespace QPPhotonics.Fock

open Matrix Complex

export AxQM.Bosonic (ann cre num topProj no_ccr_finiteDim ann_apply sqrt_mul_self_cast
  ann_mul_cre cre_mul_ann ccr_trunc ccr_trunc_sector topProj_mul_ann cre_mul_topProj comm_ann_num
  comm_num_cre)

noncomputable section

variable (N : ℕ)

/-- `[a, a†²] = 2a† − (N + 1)·|N⟩⟨N| a†` (truncation defect on the right). -/
theorem comm_ann_cre_sq :
    ann N * (cre N * cre N) - (cre N * cre N) * ann N =
      (2 : ℂ) • cre N - ((N : ℂ) + 1) • (topProj N * cre N) := by
  have h : ann N * (cre N * cre N) - (cre N * cre N) * ann N =
      (ann N * cre N - cre N * ann N) * cre N + cre N * (ann N * cre N - cre N * ann N) := by
    noncomm_ring
  rw [h, ccr_trunc, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    cre_mul_topProj, smul_zero, sub_zero, two_smul]
  abel

end

end QPPhotonics.Fock
