# Source anchors

Heim et al., [Versatile photonic integration of modulation-free stabilized lasers](https://doi.org/10.1038/s41586-026-11487-3).
Line numbers count newlines in [the reading-order extraction](source/paper_text_flow.txt).
All names below are in [NatureLasers](lean/NatureLasers.lean). The JSON paths
are relative to [targets](source/metrics.json).

| Lines | Source and interpretation | Declarations |
|---|---|---|
| 1246–1250 | Methods, T1. Reverse integrate the frequency-noise PSD to 1/π rad². Use the lower frequency as ILW. | Spectrum, area_antitone, area_continuous, ilw_exists_iff, area_strictAnti_of_pos, unique_ilw, unique_ilw_of_pos, positive_no_crossing, threshold_separates, spectrum_witness |
| 307, 672–677 | T2. Hot cavity lowers Schawlow–Townes noise floor. Intrinsic FLW governs high-offset floor. Common positive proportionality is an added hypothesis. | Intrinsic, lower_floor |
| 391–394, 458–461, 600, 672–675, 909–910 | T2. Feedback toward TRN in band. Both devices show about six orders of suppression near 100 Hz. | Servo, tracking, above_band_excluded, servo_witness, reported.nearHz, reported.approxOrders, nominal_suppression |
| 393–405, 1216–1218 | T3 and T2. 4 m, 25 µm spacing, estimated crossover ≈835 Hz. ECTL 2–50 kHz approach band. | ValidityRegime, regime_mono, band_valid, decorrelation_in_band, below_invalid |
| 27–30, 147–151, 410–416 | T4 unpackaged. Abstract FLW 1.7–10.5 Hz over nominal 60 nm. Body 1.65–10.48 Hz at sampled wavelengths spanning 1515–1570 nm. ILW 299–505 Hz over 30 nm, three samples, 299 Hz at 1540 nm. ADEV 6.5×10⁻¹³ at 0.08 ms, drift 225 kHz/s. | Report fields ectlAbstractHz through driftKHzPerS |
| 29–30, 425–426, 616 | T4 packaged hybrid. FLW 6.6 Hz and ILW 159.7 Hz at 1532 nm. | packagedFlwHz, packagedIlwHz, packagedNm |
| 31–32, 158–159, 446, 461, 604, 908–917 | T4 SBS. Abstract 4 Hz FLW, 74 Hz ILW, ADEV 2.8×10⁻¹³ at 5 ms. Detailed results 3.99 Hz, 74.2 Hz and 5.12 ms. Output 9 mW. | sbsAbstractFlwHz through sbsMW |
| 371–372, 386–387 | T4. Loaded coil Q 28 million, FSR 48 MHz and slopes 0.14–0.53 MHz/V. Loaded Vernier Q 1.65 million at 1550 nm. | coilM through vernierQAtNm |
| All above | Rational transcriptions and nominal values, with separate precision for abstract and detailed results. | reported, Certificate, certificate_witness, linewidth_checks, wrong_pdf |

The T1 proofs analyze the Methods definition on a finite band. Interior
positivity of the PSD is a sufficient hypothesis for uniqueness when a
crossing exists. The flat spectra are mathematical examples. No measured
spectrum is assumed to satisfy strict positivity.

The tracking bound uses a chosen pointwise response model. It does not
reconstruct the missing SI §5 transfer function. The Methods rule is used
literally without a beta-line equivalence or a change of spectral weighting.
Below crossover the paper cautions that winding correlations raise true TRN
above the model and environmental noise dominated the observations. The
100 Hz report therefore cannot establish decorrelation.


## Abstract and detailed results

Each Printed index refers to the LF line containing that value in paper_text_flow.txt.
FLW denotes fundamental linewidth and ILW denotes integral linewidth.

| Quantity | Abstract | Detailed body | Lean compatibility check |
|---|---|---|---|
| Unpackaged ECTL FLW | L27, 1.7–10.5 Hz | L147, 1.65–10.48 Hz | ectl_flw_precision |
| SBS FLW | L32, 4 Hz | L461, 3.99 Hz | sbs_flw_precision |
| SBS ILW | L32, 74 Hz | L461, 74.2 Hz | sbs_ilw_precision |
| SBS ADEV and averaging time | L32, 2.8 × 10⁻¹³ at 5 ms | L604, 2.8 × 10⁻¹³ at 5.12 ms | sbs_adev_precision |

The detailed SBS values also appear in the Fig. 5 caption at lines 908 and 917.
The overview at lines 158–159 uses mixed precision. The certificate uses the
detailed results above for its body entries.

## Error generation and feedback actuation

The paper uses “modulation-free” for [frequency discrimination in the
CL-MZI](source/paper_text_flow.txt#L159-L161). The cavity phase response
provides the error signal directly, without the [phase modulation and
demodulation used in classical PDH](source/paper_text_flow.txt#L336-L340).
[Laser locking](source/paper_text_flow.txt#L1264-L1272) separates that
dither-free readout from the servo driving the ECTL injection current.
For the SBS laser, [Fig. 5a](source/paper_text_flow.txt#L906-L908) labels
the fast actuator “Intmod”. The servo [modulates pump power and uses a
microheater for slow feedback](source/paper_text_flow.txt#L1278-L1280).
The `Servo` bound assumes a response at one frequency. It makes no claim
that every part of the feedback loop operates without modulation.

## Film deposition and waveguide geometry

[Fabrication](source/paper_text_flow.txt#L1093-L1102) reports an initial
75 nm Si₃N₄ film, then etching, cleaning and a second Si₃N₄ deposition.
The [SBS device description](source/paper_text_flow.txt#L1159-L1164)
reports a 6 µm wide, 80 nm thick waveguide. These numbers describe
different stages. Methods gives no thickness for the second deposition,
so subtracting the two numbers cannot establish its thickness. Neither
dimension enters the Lean certificate or the thermal validity predicate.
