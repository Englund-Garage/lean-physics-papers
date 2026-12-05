/-
Single home for `Arxiv2206_03670.ZALM.pSuccess` (ZALM 2023, Eq. (16)).

`ZalmMemoryLimited` and `ZalmSourceLimitedRateLimit` restated this definition
verbatim, including the docstring. The copies were textually identical.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Arxiv2206_03670.ZALM

/-- Eq. (16)/(F2): probability that both stations detect photons within `N` attempts,
`p_success = η (1 - (1-√η)^(2N)) / (1 - (1-√η)^2)`; `N` is real so Eq. (18)'s limit makes sense. -/
noncomputable def pSuccess (η N : ℝ) : ℝ :=
  η * ((1 - (1 - Real.sqrt η) ^ (2 * N)) / (1 - (1 - Real.sqrt η) ^ 2))

end Arxiv2206_03670.ZALM
