import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory Real

namespace NatureLasers

/-- Frequency-noise PSD and its Methods reverse integral, in the reported convention. -/
structure Spectrum (lo hi : ℝ) where
  psd : ℝ → ℝ
  ordered : lo ≤ hi
  nonneg : ∀ x ∈ Icc lo hi, 0 ≤ psd x
  integrable : ∀ x ∈ Icc lo hi, IntervalIntegrable psd volume x hi
  area : ℝ → ℝ
  integral : ∀ x, area x = ∫ t in x..hi, psd t

variable {lo hi : ℝ}

theorem area_antitone (s : Spectrum lo hi) : AntitoneOn s.area (Icc lo hi) := by
  intro x hx y hy hxy
  rw [s.integral, s.integral]
  apply intervalIntegral.integral_mono_interval hxy hy.2 le_rfl _ (s.integrable x hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact s.nonneg t ⟨hx.1.trans ht.1.le, ht.2⟩

theorem unique_ilw (s : Spectrum lo hi) (hc : ContinuousOn s.area (Icc lo hi))
    (hs : StrictAntiOn s.area (Icc lo hi)) (mass : 1 / π ≤ s.area lo) :
    ∃! f, f ∈ Icc lo hi ∧ s.area f = 1 / π := by
  have top : s.area hi = 0 := by rw [s.integral, intervalIntegral.integral_same]
  have low : s.area hi ≤ 1 / π := by
    rw [top]
    exact (div_pos one_pos Real.pi_pos).le
  obtain ⟨f, hf, he⟩ := intermediate_value_Icc' s.ordered hc
    (show 1 / π ∈ Icc (s.area hi) (s.area lo) from ⟨low, mass⟩)
  exact ⟨f, ⟨hf, he⟩, fun _ h => hs.injOn h.1 hf (h.2.trans he.symm)⟩

/-- An interval-integrable spectrum already has a continuous reverse integral. -/
theorem area_continuous (s : Spectrum lo hi) : ContinuousOn s.area (Icc lo hi) := by
  have h := s.integrable lo (left_mem_Icc.mpr s.ordered)
  rw [intervalIntegrable_iff'] at h
  have hc := intervalIntegral.continuousOn_primitive_interval_left h
  rw [uIcc_of_le s.ordered] at hc
  exact hc.congr (fun x _ => s.integral x)

/-- A threshold can be missed if the measured band contains insufficient area. -/
theorem ilw_exists_iff (s : Spectrum lo hi) :
    (∃ f ∈ Icc lo hi, s.area f = 1 / π) ↔ 1 / π ≤ s.area lo := by
  constructor
  · rintro ⟨f, hf, he⟩
    rw [← he]
    exact area_antitone s (left_mem_Icc.mpr s.ordered) hf hf.1
  · intro mass
    have low : s.area hi ≤ 1 / π := by
      rw [s.integral, intervalIntegral.integral_same]
      exact (div_pos one_pos Real.pi_pos).le
    exact intermediate_value_Icc' s.ordered (area_continuous s)
      (show 1 / π ∈ Icc (s.area hi) (s.area lo) from ⟨low, mass⟩)

/-- Interior positivity suffices. No endpoint positivity or PSD continuity is needed. -/
theorem area_strictAnti_of_pos (s : Spectrum lo hi)
    (hp : ∀ t ∈ Ioo lo hi, 0 < s.psd t) : StrictAntiOn s.area (Icc lo hi) := by
  intro x hx y hy hxy
  have hpart := (s.integrable x hx).trans (s.integrable y hy).symm
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hpart
    (fun t ht => hp t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩) hxy
  rw [s.integral y, s.integral x,
    ← intervalIntegral.integral_add_adjacent_intervals hpart (s.integrable y hy)]
  exact lt_add_of_pos_left _ hpos

theorem unique_ilw_of_pos (s : Spectrum lo hi)
    (hp : ∀ t ∈ Ioo lo hi, 0 < s.psd t) (mass : 1 / π ≤ s.area lo) :
    ∃! f, f ∈ Icc lo hi ∧ s.area f = 1 / π :=
  unique_ilw s (area_continuous s) (area_strictAnti_of_pos s hp) mass

/-- Strict positivity alone does not force a crossing on a finite band. -/
theorem positive_no_crossing : ∃ s : Spectrum 0 1,
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < s.psd t) ∧ ¬ ∃ f ∈ Icc (0 : ℝ) 1, s.area f = 1 / π := by
  have hp : 0 < 1 / π := div_pos one_pos Real.pi_pos
  let s : Spectrum 0 1 :=
    { psd := fun _ => (1 / π) / 2
      ordered := zero_le_one
      nonneg := fun _ _ => (half_pos hp).le
      integrable := fun _ _ => intervalIntegrable_const
      area := fun x => (1 - x) * ((1 / π) / 2)
      integral := fun x => by simp [intervalIntegral.integral_const, mul_div_assoc] }
  refine ⟨s, fun _ _ => half_pos hp, ?_⟩
  rw [ilw_exists_iff]
  simpa [s] using (half_lt_self hp).not_ge

theorem threshold_separates (s : Spectrum lo hi) {x y c : ℝ}
    (hx : s.area x = 1 / π) (hy : s.area y = c) (hc : c ≠ 1 / π) : x ≠ y := by
  rintro rfl
  exact hc (hy.symm.trans hx)

/-- Flat unit PSD with the crossing at the included lower endpoint. -/
theorem spectrum_witness : ∃ s : Spectrum 0 (1 / π),
    ContinuousOn s.area (Icc 0 (1 / π)) ∧ StrictAntiOn s.area (Icc 0 (1 / π)) ∧
    s.area 0 = 1 / π := by
  refine ⟨{ psd := fun _ => 1
            ordered := (div_pos one_pos Real.pi_pos).le
            nonneg := fun _ _ => zero_le_one
            integrable := fun _ _ => intervalIntegrable_const
            area := fun x => 1 / π - x
            integral := fun x => by simp [intervalIntegral.integral_const] },
          (continuous_const.sub continuous_id).continuousOn, ?_, sub_zero _⟩
  exact fun _ _ _ _ h => sub_lt_sub_left h _

/-- Pointwise in-band idealization. Gain is the effective magnitude |1 + L|.
The residual excess above the reference is attenuated by gain squared. -/
structure Servo (offset bandwidth : ℝ) where
  inBand : 0 ≤ offset ∧ offset ≤ bandwidth
  reference : ℝ
  free : ℝ
  gain : ℝ
  closed : ℝ
  physical : 0 ≤ reference ∧ reference ≤ free
  gain_pos : 0 < gain
  response : closed = reference + (free - reference) / gain ^ 2

theorem tracking {f b : ℝ} (s : Servo f b) {ε : ℝ} (hε : 0 < ε)
    (large : (s.free - s.reference) / ε ≤ s.gain ^ 2) :
    s.reference ≤ s.closed ∧ s.closed ≤ s.reference + ε := by
  rw [s.response]
  have hp := pow_pos s.gain_pos 2
  refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr s.physical.2) hp.le),
    add_le_add le_rfl ((div_le_iff₀ hp).mpr ?_)⟩
  rw [mul_comm]
  exact (div_le_iff₀ hε).mp large

/-- The in-band model cannot be instantiated above the servo bandwidth. -/
theorem above_band_excluded {f b : ℝ} (h : b < f) : ¬ Nonempty (Servo f b) :=
  fun ⟨s⟩ => (not_le.mpr h) s.inBand.2

theorem servo_witness : ∃ s : Servo 1 2, s.reference < s.closed ∧ s.closed < s.free := by
  refine ⟨⟨by norm_num, 1, 5, 2, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- Conditional calibration for the intrinsic high-offset floor at fixed scale. -/
structure Intrinsic (scale : ℝ) where
  floorPSD : ℝ
  flwHz : ℝ
  positive : 0 < scale
  nonnegative : 0 ≤ floorPSD
  calibration : flwHz = scale * floorPSD

theorem lower_floor {k : ℝ} (a b : Intrinsic k) (h : a.floorPSD < b.floorPSD) :
    a.flwHz < b.flwHz := by
  rw [a.calibration, b.calibration]
  exact mul_lt_mul_of_pos_left h a.positive

/-- A printed value indexed by its one-based LF line in source/paper_text_flow.txt. -/
structure Printed (line : ℕ) (α : Type) where
  value : α

/-- Positive readings compatible with the abstract display bin, ties upward.
This checks the two printed numbers without inferring the unrounded measurement. -/
def DisplayCompatible (step summary detail : ℚ) : Prop :=
  0 < step ∧ summary - step / 2 ≤ detail ∧ detail < summary + step / 2

/-- Numeric transcriptions. Approximate quantities retain their nominal values. -/
structure Report where
  ectlAbstractHz : Printed 27 (ℚ × ℚ)
  ectlBodyHz : Printed 147 (ℚ × ℚ)
  sampledNm : ℚ × ℚ
  tuningApproxNm : ℚ
  ilwHz : ℚ × ℚ
  ilwSpanNm : ℚ
  ilwSampleNmHz : ℚ × ℚ
  adevAndMs : ℚ × ℚ
  driftKHzPerS : ℚ
  packagedFlwHz : ℚ
  packagedIlwHz : ℚ
  packagedNm : ℚ
  sbsAbstractFlwHz : Printed 32 ℚ
  sbsBodyFlwHz : Printed 461 ℚ
  sbsAbstractIlwHz : Printed 32 ℚ
  sbsBodyIlwHz : Printed 461 ℚ
  sbsAbstractAdevAndMs : Printed 32 (ℚ × ℚ)
  sbsBodyAdevAndMs : Printed 604 (ℚ × ℚ)
  sbsMW : ℚ
  coilM : ℚ
  coilQ : ℚ
  fsrMHz : ℚ
  slopesMHzPerV : ℚ × ℚ
  vernierQAtNm : ℚ × ℚ
  spacingUm : ℚ
  crossoverHz : ℚ
  trnBandHz : ℚ × ℚ
  nearHz : ℚ
  approxOrders : ℕ

def reported : Report where
  ectlAbstractHz := ⟨(17/10, 105/10)⟩
  ectlBodyHz := ⟨(165/100, 1048/100)⟩
  sampledNm := (1515, 1570)
  tuningApproxNm := 60
  ilwHz := (299, 505)
  ilwSpanNm := 30
  ilwSampleNmHz := (1540, 299)
  adevAndMs := (65/10^14, 8/100)
  driftKHzPerS := 225
  packagedFlwHz := 66/10
  packagedIlwHz := 1597/10
  packagedNm := 1532
  sbsAbstractFlwHz := ⟨4⟩
  sbsBodyFlwHz := ⟨399/100⟩
  sbsAbstractIlwHz := ⟨74⟩
  sbsBodyIlwHz := ⟨742/10⟩
  sbsAbstractAdevAndMs := ⟨(28/10^14, 5)⟩
  sbsBodyAdevAndMs := ⟨(28/10^14, 512/100)⟩
  sbsMW := 9
  coilM := 4
  coilQ := 28000000
  fsrMHz := 48
  slopesMHzPerV := (14/100, 53/100)
  vernierQAtNm := (1650000, 1550)
  spacingUm := 25
  crossoverHz := 835
  trnBandHz := (2000, 50000)
  nearHz := 100
  approxOrders := 6

def pdfSha256 : String := "fea6e2cd2673968fc0be88d9bced16f01f80f36438ee5b340357dc438db31d2e"
def metricsSha256 : String := "ac71914ed4e98a0c5209cb915272af8d35bc4aa5930a01b459d8ffdde71e526d"

structure Certificate (pdf metrics : String) where
  pdfMatch : pdf = pdfSha256
  metricsMatch : metrics = metricsSha256
  data : Report
  matchesReport : data = reported

theorem wrong_pdf {pdf metrics : String} (h : pdf ≠ pdfSha256) :
    ¬ Nonempty (Certificate pdf metrics) := fun ⟨c⟩ => h c.pdfMatch

variable {pdf metrics : String} (c : Certificate pdf metrics)

theorem nominal_suppression : c.data.nearHz = 100 ∧
    (10 : ℕ) ^ c.data.approxOrders = 1000000 := by
  rw [c.matchesReport]
  norm_num [reported]

theorem ectl_flw_precision :
    DisplayCompatible (1/10) c.data.ectlAbstractHz.value.1 c.data.ectlBodyHz.value.1 ∧
    DisplayCompatible (1/10) c.data.ectlAbstractHz.value.2 c.data.ectlBodyHz.value.2 := by
  rw [c.matchesReport]
  norm_num [reported, DisplayCompatible]

theorem sbs_flw_precision :
    DisplayCompatible 1 c.data.sbsAbstractFlwHz.value c.data.sbsBodyFlwHz.value := by
  rw [c.matchesReport]
  norm_num [reported, DisplayCompatible]

theorem sbs_ilw_precision :
    DisplayCompatible 1 c.data.sbsAbstractIlwHz.value c.data.sbsBodyIlwHz.value := by
  rw [c.matchesReport]
  norm_num [reported, DisplayCompatible]

theorem sbs_adev_precision :
    c.data.sbsAbstractAdevAndMs.value.1 = c.data.sbsBodyAdevAndMs.value.1 ∧
    DisplayCompatible 1 c.data.sbsAbstractAdevAndMs.value.2 c.data.sbsBodyAdevAndMs.value.2 := by
  rw [c.matchesReport]
  norm_num [reported, DisplayCompatible]

/-- The lower ECTL endpoint is a tie. The adjacent lower bin excludes it. -/
theorem reject_lower_bin : ¬ DisplayCompatible (1/10) (16/10) c.data.ectlBodyHz.value.1 := by
  rw [c.matchesReport]
  norm_num [reported, DisplayCompatible]

theorem linewidth_checks : c.data.ectlBodyHz.value.2 < c.data.ilwHz.1 ∧
    c.data.packagedFlwHz < c.data.packagedIlwHz ∧ ¬ c.data.sbsBodyIlwHz.value ≤ c.data.sbsBodyFlwHz.value := by
  rw [c.matchesReport]
  norm_num [reported]

/-- Domain of the independent-winding approximation, with nominal threshold. -/
def ValidityRegime (f : ℝ) : Prop :=
  c.data.coilM = 4 ∧ c.data.spacingUm = 25 ∧ (c.data.crossoverHz : ℝ) < f

theorem regime_mono {x y : ℝ} (h : ValidityRegime c x) (hxy : x ≤ y) :
    ValidityRegime c y := ⟨h.1, h.2.1, h.2.2.trans_le hxy⟩

theorem band_valid {f : ℝ} (hf : f ∈ Icc (c.data.trnBandHz.1 : ℝ) (c.data.trnBandHz.2 : ℝ)) :
    ValidityRegime c f := by
  apply regime_mono c _ hf.1
  unfold ValidityRegime
  rw [c.matchesReport]
  norm_num [reported]

theorem decorrelation_in_band (independent : ℝ → Prop)
    (model : ∀ f, ValidityRegime c f → independent f) {f : ℝ}
    (hf : f ∈ Icc (c.data.trnBandHz.1 : ℝ) (c.data.trnBandHz.2 : ℝ)) : independent f :=
  model f (band_valid c hf)

theorem below_invalid {f : ℝ} (hf : f ≤ 835) : ¬ ValidityRegime c f := by
  unfold ValidityRegime
  rw [c.matchesReport]
  norm_num [reported]
  exact hf

theorem certificate_witness : ∃ c : Certificate pdfSha256 metricsSha256,
    ValidityRegime c 2000 ∧ ¬ ValidityRegime c 100 := by
  refine ⟨⟨rfl, rfl, reported, rfl⟩, ?_⟩
  norm_num [ValidityRegime, reported]

end NatureLasers
