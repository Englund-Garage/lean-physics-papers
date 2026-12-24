# Trust boundary

## 1. Mathematical results

For an ordered real interval, Spectrum requires a nonnegative PSD, integrability
on each tail and an equality tying the area function to the actual interval
integral. Interval inclusion gives antitonicity. Continuity, strict decrease
and sufficient total area give a unique 1/π crossing including endpoint cases.
A constant unit spectrum witnesses the hypotheses. Distinct thresholds cannot
share a crossing, even without strict decrease.

At a point within the servo bandwidth, positive effective gain squared at
least (free − reference)/ε puts closed PSD in [reference, reference + ε]
for ε > 0. A concrete response has 1 < 2 < 5. A lower intrinsic floor implies
a lower FLW at common positive calibration. The nominal coil regime is
upward closed and covers the closed ECTL band. Independence there follows
only under the explicit model implication.

## 2. Data and checks

| File | SHA-256 |
|---|---|
| source/s41586-026-11487-3.pdf | fea6e2cd2673968fc0be88d9bced16f01f80f36438ee5b340357dc438db31d2e |
| source/metrics.json | c675d246f127d2f92c7449ab0a88eb57217233cb444379b6a60dd9b4f5efcc0e |

The repository check recomputes both hashes and checks the extraction
digests recorded in the JSON. Certificate requires equality to both Lean
strings and to the entire reported record. Arithmetic uses exact rationals
for printed decimals. The upper unpackaged body FLW is below the lower
reported ILW. The packaged and SBS values have the same ordering. The
nominal six orders give 10⁶, with no inferred precision or experimental lower
bound. A mismatched PDF precludes a certificate. The regime excludes every
frequency at or below 835 Hz. The certificate witness includes 2000 Hz and
excludes 100 Hz.

The four precision checks retain separate readings from eight source locations
(including shared lines). The repository check matches each JSON value to text
at its specified line and to the corresponding line index and rational literal
in Lean. The previous metrics digest was
`a4c1936a0531c51a9cf79b0b4296b0fca7fbcd4336ef951de3dfd19c98c744c8`.
Only reporting_precision metadata was added to that JSON.

For display step h and abstract reading a, DisplayCompatible checks that
the detailed value lies in [a − h/2, a + h/2). This nearest, ties-up
convention is an explicit compatibility test. The authors do not specify
a tie rule. At h = 0.1 Hz, 1.65 Hz is the lower boundary for 1.7 Hz and
is excluded from the 1.6 Hz bin (reject_lower_bin). The SBS linewidths
use 1 Hz steps. For ADEV the two printed deviations agree exactly and
the 1 ms test applies only to the averaging time. No identity between
measurements at distinct exact times is inferred.

## 3. Trust and assumptions

Lean 4.36.0 kernel, propext, Classical.choice and Quot.sound. Unchanged
lake-manifest.json pins foundation-ax fa2a566aecdf80621db2e64b079cd89a330d7c75,
AxQMLib 1bc3602193961227cad4f5fd3ae794fb584c05b6 and Mathlib
8b36beaad4bfbdbc36285e5df5e95964af6b2545. This library imports Mathlib.
Lean's bundled leanchecker replays the paper module against compiled imports
using the same kernel. It is not an independent kernel implementation.

File identification relies on checkout integrity, Python hashlib and SHA-256.
Correspondence of the handwritten record to the PDF and JSON requires human
review against ANCHORS.md. The kernel checks neither extraction nor
experimental accuracy. For physical use one must separately justify the PSD
hypotheses, the estimated crossover, independent-winding model, and the
following idealizations chosen for this formalization.

* Servo assumes the excess over the reference is divided by |1 + L|².
  This excludes extra disturbances and makes no prediction at a servo bump.
* Intrinsic assumes proportional calibration at fixed positive scale.
  No numerical conversion from white noise to linewidth is asserted.
