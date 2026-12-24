# BRIEF — LW-116: Anchored Lean 4 TCB formalization of Blumenthal et al., Nature 2026 (modulation-free stabilized lasers)

Owner approval: Dirk approved (relayed by NSF-NQVL-ORAQL, 2026-12-23) building an anchored Lean 4 TCB
formalization (skill: lean-anchored-tcb-proof-carrying-code) of this paper. Session: tmux `lw-blumenthal-2026`
on dirks-mac-studio-3 (Codex `gpt-6.3-astra`). Work autonomously; log progress in
`~/lean4work/blumenthal-nature-2026/RESULTS.md`.

## Source (hash-bound)
- PDF: `papers/nature/s41586-026-11487-3/source/s41586-026-11487-3.pdf` (10 pp, 2,356,911 bytes, CC BY 4.0)
- **PDF SHA-256: `fea6e2cd2673968fc0be88d9bced16f01f80f36438ee5b340357dc438db31d2e`** (verified on box and on Studio 3)
- Extracted text: `source/paper_text.txt` (pdftotext -layout, sha256 392fe7679b49...) and
  `source/paper_text_flow.txt` (pdftotext reading order, sha256 09e0aeaa3348...).
- Metrics JSON: `source/metrics.json` (bind its SHA-256 too; record it in TCB.md).
- Title: "Versatile photonic integration of modulation-free stabilized lasers", Heim, D.A.S., et al.;
  Daniel J. Blumenthal (UCSB); Nature, DOI 10.1038/s41586-026-11487-3.
- The main PDF has **no numbered equations**; the CL-MZI transfer function is in SI section 5 (not attached).
  Do not invent equations from the SI. Formalize definitions/relations that the main text states in words,
  and label anything imported from standard references (e.g. the reverse-integration definition, FLW = white
  frequency-noise floor x pi) with its source and as a named assumption/definition.

## Repo, branch, toolchain
- Repo: `Englund-Garage/lean-physics-papers` ("Dirk Englund's Lean 4-formalized physics papers, kernel-checked,
  standard axioms only"). Worktree: `~/lean4work/blumenthal-nature-2026/wt-lw116`, branch
  `lw116/blumenthal-nature-2026-stabilized-lasers` from origin/main `e9943aa`.
- Reuse EXACTLY: `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` pins
  foundation-ax (QITFoundation) `fa2a566a...`, AxQMLib `1bc36021...`, Mathlib `8b36beaa...`. Do not bump pins.
- Existing papers live under `papers/arxiv/<id>/`; `tools/check_repo.py` only iterates `papers/arxiv/` and
  `tools/AxiomAudit.lean` only audits modules whose root starts with `Arxiv`/`P...`. Put this paper under
  `papers/nature/s41586-026-11487-3/` and **extend** check_repo.py + AxiomAudit.lean (and CI if needed) so the new
  library is covered by the same hygiene + axiom audit, without weakening checks on existing papers. Add a
  `[[lean_lib]]` entry in lakefile.toml. Reuse the prebuilt package cache from
  `~/lean4work/lw72/src/lean-physics-papers/lean-physics-papers/.lake/packages` (copy or symlink) instead of
  rebuilding Mathlib. Respect host load; if a host-lock helper exists, use it.

## Formalization targets (verified against the PDF text)
1. **1/pi reverse-integration integral linewidth.** Methods: "integrated the power spectral density of the
   frequency noise from the maximum Fourier frequency downwards until the cumulative integral reached
   1/pi rad^2, with the lower Fourier-frequency limit at that point defining the 1/pi ILW."
   Formalize: for a frequency-noise PSD S_nu : R -> R (nonnegative, integrable on [f, fmax]), the reverse
   cumulative integral I(f) = ∫_f^{fmax} S_nu; the 1/pi ILW is the f solving I(f) = 1/pi (existence/uniqueness
   under stated hypotheses, e.g. continuity + strict monotonicity of I); prove basic properties
   (monotonicity of I, uniqueness of the crossing, relation to beta-separation-line style area definitions
   only if stated). 
2. **Fundamental linewidth vs Schawlow–Townes floor and servo-bandwidth suppression toward coil TRN floor.**
   Paper: hot cavity "lowers the Schawlow–Townes noise floor (intrinsic laser linewidth)"; "Within the servo
   bandwidth, the cold-cavity feedback loop suppresses low-to-mid Fourier-frequency noise ... down to the TRN
   floor of the reference cavity. Beyond the servo bandwidth, the floor ... is governed by the intrinsic FLW";
   "approximately 6 orders of magnitude of frequency-noise reduction near the 100-Hz Fourier frequency offset".
   Formalize the closed-loop noise relation S_closed = S_free / |1 + L(f)|^2 (or the suppression factor as a
   named model) and prove: within the servo band, if loop gain is large the closed-loop PSD is driven toward
   the reference floor; the "~6 orders of magnitude" = factor ~1e6 statement as a hash-bound reported value /
   checkable inequality on certificate data, not a theorem about the physics.
3. **Thermal-decorrelation regime.** "for the 25-µm centre-to-centre spacing of our 4-m coil resonators,
   [thermally independent adjacent windings] hold above an estimated crossover Fourier frequency
   νc ≈ 835 Hz (SI section 8)". Formalize the regime predicate (spacing = 25 µm -> decorrelation valid for
   f > νc, νc ≈ 835 Hz) as a ValidityRegime hypothesis bound to the certificate; prove the regime is
   monotone in Fourier frequency and that claims restricted to the TRN-limited band (2–50 kHz) lie above νc.
4. **Reported device metrics as SHA-bound measured hypotheses** (never axioms), in a certificate structure
   carrying pdfSha256 = fea6e2cd...:
   - Unpackaged ECTL: FLW 1.7–10.5 Hz (abstract) / 1.65–10.48 Hz (body, 1515–1570 nm) across ~60-nm tuning;
     ILW 299–505 Hz over 30-nm range (299 Hz at 1540 nm); ADEV 6.5e-13 at 0.08 ms; drift 225 kHz/s.
   - Packaged hybrid-integrated ECTL: 6.6-Hz FLW, 159.7-Hz ILW at 1,532 nm.
   - SBS laser: FLW 4 Hz (abstract) / 3.99 Hz (body); ILW 74 Hz (abstract) / 74.2 Hz (body); ADEV 2.8e-13 at
     5 ms (abstract) / 5.12 ms (body); 9 mW output.
   - 4-m coil resonator: loaded Q = 28 million, FSR = 48 MHz, error-signal slopes 0.14–0.53 MHz/V.
   - Vernier rings: loaded Q = 1.65 million at 1,550 nm.
   Note abstract vs body rounding differences explicitly (do not silently pick one).

## Full anchored-TCB gate (all required before calling anything "verified")
1. Pinned `lean-toolchain` + `lake-manifest.json` (unchanged pins above).
2. `#print axioms` on EVERY top-level theorem: only `propext`, `Classical.choice`, `Quot.sound`. Zero
   `sorry`/`sorryAx`/`native_decide`/`Lean.ofReduceBool`/`implemented_by`/`extern`/`axiom`/`opaque`. Save the
   audit log in the paper dir.
3. All outside/reported numbers enter as named hypotheses / certificate structures bound to the PDF SHA-256
   and the metrics JSON SHA-256 — NEVER as axioms. Include a Lean-side or script-side check that the recorded
   hash equals `shasum -a 256` of the committed PDF.
4. `TCB.md` next to the proof with 3 layers: (a) proven outright, (b) hash-bound checked data (certificate +
   hashes), (c) trusted assumptions + rationale (Lean kernel, toolchain, nothing else unlisted).
5. Independent kernel replay of compiled .olean files with `leanchecker` (ships with Lean 4.36; `lean4checker`
   binary not installed — if you build lean4checker from source at the matching v4.36.0 tag, record that too).
   Record checker version + full output in the paper dir and PR.
6. Negative controls: perturbed inputs / stricter specs that must fail or are proved false (e.g. a certificate
   with a wrong PDF hash rejected; claiming ILW below FLW contradicted; a band below νc not in the
   decorrelated regime; 1/pi threshold replaced by a different constant changes the crossing), showing the
   obligations are non-vacuous. Also provide satisfiability witnesses.
Also: ANCHORS.md mapping paper statements -> Lean declarations (pattern of papers/arxiv/2009.13029),
README.md, formalization.yaml (v0.4 style; DOI instead of arXiv id).

## Deliverable & rules
- Open a **draft PR** to Englund-Garage/lean-physics-papers from `lw116/blumenthal-nature-2026-stabilized-lasers`.
  PR body must record: git commit, toolchain + manifest revs, axiom list per theorem, PDF + metrics SHA-256,
  checker version + output, negative-control results.
- **Never merge, never self-approve, never use --admin, never force-push.** Merges need >= 1 non-author
  approval at HEAD and no unanswered real DEFECTS.
- **No direct production neo4j-shared writes.** Instead write a `:Formalization` receipt JSON
  (`papers/nature/s41586-026-11487-3/formalization_receipt.json`) for @nonlocally-projects / kg-submissions to
  index: doi, pdf sha256, repo, branch, commit, library, theorem names + axiom lists, TCB layers, checker result.
- No paid usage credits. Do not touch Dirk's interactive `ms:*`, `orgk`, `fleet-ops`, or other `lw-*`/`agy-*` panes.
- Do not write to /workspace on the shared box (disk full); everything stays on Studio 3.
metrics.json SHA-256: a4c1936a0531c51a9cf79b0b4296b0fca7fbcd4336ef951de3dfd19c98c744c8
