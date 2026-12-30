#!/usr/bin/env python3
"""Repository hygiene + metadata checks for lean-physics-papers.

Checks (fail on any violation):
  * every papers/{arxiv,nature}/<id>/ has formalization.yaml, README.md, lean/<Lib>.lean
  * formalization.yaml: version v0.4, arxiv id or DOI matches the directory, sorry_count 0,
    status.axioms subset of the allow-list, lean_library registered in lakefile.toml
  * Lean sources: no sorry/admit/native_decide/axiom/opaque/implemented_by/unsafe/@[extern]
  * imports only Mathlib, Lean core, or the paper's own library
  * lean-toolchain is the shared v4.36.0 pin
  * with --audit LOG: per-paper axioms from tools/AxiomAudit.lean equal status.axioms in the yaml
"""
import hashlib, json, re, sys, pathlib, argparse

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Upstream libraries a paper may import besides Mathlib: foundation-ax (QITFoundation.*) and AxQMLib
# (AxQM.*, ToMathlib.*), whose quantum postulates are structures, not Lean axioms; plus the shared
# in-repo libraries.
EXTERNAL_ROOTS = ("QITFoundation", "AxQM", "ToMathlib")
SHARED_ROOTS = ("QPPhotonics", "QuantumOptimization")
BANNED = re.compile(r"\b(sorry|sorryAx|ofReduceBool|admit|native_decide|implemented_by|unsafe)\b|^\s*(private\s+)?(axiom|opaque)\s|@\[extern", re.M)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)

def yaml_field(text, key):
    m = re.search(rf"^\s*{re.escape(key)}:\s*\"?([^\"\n]*)\"?", text, re.M)
    return m.group(1).strip() if m else None

def yaml_axioms(text):
    m = re.search(r"^status:\n  axioms:\n((?:    - .*\n)+)", text, re.M)
    return {l.split('"')[1] for l in m.group(1).splitlines()} if m else None

def check_laser_receipt(paper, names):
    """Bind the indexing receipt to the paper inputs and committed Lean outputs."""
    def unique_fields(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate receipt key")
        return obj

    receipt = json.loads((paper / "formalization_receipt.json").read_bytes(),
                         object_pairs_hook=unique_fields)
    if receipt["library"] != "NatureLasers" or receipt["doi"] != "10.1038/" + paper.name:
        raise ValueError("receipt library or DOI mismatch")
    for key, filename in (("pdf_sha256", paper.name + ".pdf"), ("metrics_sha256", "metrics.json")):
        if receipt[key] != hashlib.sha256((paper / "source" / filename).read_bytes()).hexdigest():
            raise ValueError(f"receipt {key} mismatch")

    theorems = receipt["theorems"]
    qualified = [f"NatureLasers.{name}" for name in names]
    if not isinstance(theorems, dict) or sorted(theorems) != sorted(qualified):
        raise ValueError("receipt theorem list mismatch")
    expected = []
    for name in qualified:
        axioms = theorems[name]
        if not isinstance(axioms, list) or not set(axioms) <= ALLOWED or len(set(axioms)) != len(axioms):
            raise ValueError(f"invalid receipt axioms for {name}")
        expected.append(f"'{name}' depends on axioms: [{', '.join(axioms)}]" if axioms
                        else f"'{name}' does not depend on any axioms")
    if (paper / "theorem-axioms.log").read_text().splitlines() != expected:
        raise ValueError("receipt and theorem-axioms.log disagree")

    checker = receipt["checker"]
    replay = (paper / "replay.log").read_text()
    if (checker["result"] != "pass" or checker["command"] != "lake env leanchecker -v NatureLasers"
            or checker["output"] != replay or not replay.startswith("Lean (version 4.36.0,")
            or replay.splitlines()[1:] != ["replaying NatureLasers"]):
        raise ValueError("receipt and kernel replay disagree")


def check_laser_precision(src, metrics, lean):
    """Cross-check Report against the reading-order extraction and metrics."""
    data = metrics["targets"]["T4_device_metrics"]
    anchors = data["reporting_precision"]
    if anchors["source"] != "paper_text_flow.txt":
        raise ValueError("unexpected precision source")
    flow = (src / anchors["source"]).read_text().split("\n")
    code = COMMENT.sub("", lean)
    declaration, sep, body = code.partition("def reported : Report where")
    if not sep:
        raise ValueError("missing reported certificate data")
    fields = declaration.partition("structure Report where")[2].splitlines()
    assignments = body.partition("def pdfSha256")[0].splitlines()
    checked = set()

    def rational(decimal):
        whole, _, places = decimal.partition(".")
        return f"{int(whole + places)}/{10**len(places)}" if places else whole

    for device, metric, field, step in (
        ("unpackaged_ectl", "flw_hz", "ectl{}Hz", 0.1),
        ("sbs_laser", "flw_hz", "sbs{}FlwHz", 1),
        ("sbs_laser", "ilw_hz", "sbs{}IlwHz", 1),
        ("sbs_laser", "adev", "sbs{}AdevAndMs", 1),
    ):
        anchor = anchors[f"{device}.{metric}"]
        unit = "abstract_time_step_ms" if metric == "adev" else "abstract_step_hz"
        if anchor[unit] != step:
            raise ValueError(f"{field}: incorrect display step")
        for section in ("abstract", "body"):
            name = field.format(section.title())
            line = anchor[section + "_line"]
            raw = str(data[device][metric + "_" + section])
            if device == "unpackaged_ectl":
                bounds = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)[–-]([0-9]+(?:\.[0-9]+)?)", raw)
                if not bounds:
                    raise ValueError(f"{name}: expected two decimal bounds")
                lo, hi = bounds.groups()
                text = f"{lo}-{hi} Hz" if section == "abstract" else f"{lo} Hz and {hi} Hz"
                value = f"({rational(lo)}, {rational(hi)})"
            elif metric == "adev":
                time = re.fullmatch(r"2\.8e-13 at ([0-9.]+) ms", raw)
                if not time:
                    raise ValueError(f"{name}: expected SBS ADEV and time in ms")
                text = f"2.8 × 10−13 at {time[1]} ms"
                value = f"(28/10^14, {rational(time[1])})"
            else:
                label = metric[:3].upper()
                text = f"{raw}-Hz {label}" if section == "abstract" else f"{raw} Hz"
                value = rational(raw)
            typ = "(ℚ × ℚ)" if value.startswith("(") else "ℚ"
            if type(line) is not int or not 1 <= line <= len(flow):
                raise ValueError(f"{name}: invalid source line {line}")
            source_line = flow[line - 1]
            if device == "unpackaged_ectl" and section == "abstract":
                source_line = source_line.replace("–", "-")
            if not (re.search(r"(?<![0-9.])" + re.escape(text), source_line)
                    and f"  {name} : Printed {line} {typ}" in fields
                    and f"  {name} := ⟨{value}⟩" in assignments):
                raise ValueError(f"{name}: source, JSON and Lean disagree at line {line}")
            checked.add(name)

    # Independently pin the remaining transcriptions, including the units,
    # million-scale Q values, scientific notation and kHz to Hz conversion.
    ectl = data["unpackaged_ectl"]
    hybrid = data["packaged_hybrid_ectl"]
    coil = data["coil_4m"]
    rings = data["vernier_rings"]
    thermal = metrics["targets"]["T3_thermal_decorrelation"]
    noise = metrics["targets"]["T2_flw_and_noise_suppression"]

    def reading(name, literal, actual, expected, line, quote):
        if type(actual) is not type(expected) or actual != expected:
            raise ValueError(f"{name}: unexpected JSON reading")
        excerpt = "\n".join(flow[line - 1:line + quote.count("\n")])
        if not re.search(r"(?<![0-9.])" + re.escape(quote), excerpt):
            raise ValueError(f"{name}: source mismatch at line {line}")
        if f"  {name} := {literal}" not in assignments:
            raise ValueError(f"{name}: unexpected Lean transcription")
        checked.add(name)

    reading("sampledNm", "(1515, 1570)", ectl["flw_wavelength_span_nm"], "1515-1570",
            411, "1,515 nm to 1,570 nm")
    reading("tuningApproxNm", "60", ectl["tuning_range"], "nearly 60 nm / 60-nm",
            146, "tunes over nearly 60 nm")
    reading("ilwHz", "(299, 505)", ectl["ilw_hz"], "299-505", 147, "ILWs of 299–505 Hz")
    reading("ilwSpanNm", "30", ectl["ilw_span"], "30-nm range (measured 1540-1570 nm)",
            148, "measured over a 30-nm range")
    reading("ilwSampleNmHz", "(1540, 299)", ectl["ilw_at_1540nm_hz"], 299,
            411, "stabilized ECTL was 299 Hz at\n1,540 nm,")
    reading("adevAndMs", "(65/10^14, 8/100)", ectl["adev"], "6.5e-13 at 0.08 ms",
            416, "of 6.5 × 10−13 at 0.08 ms")
    reading("driftKHzPerS", "225", ectl["linear_drift"], "225 kHz/s",
            416, "with 225 kHz s−1 linear drift")
    reading("packagedFlwHz", "66/10", hybrid["flw_hz"], 6.6, 30, "achieved 6.6-Hz FLW")
    reading("packagedIlwHz", "1597/10", hybrid["ilw_hz"], 159.7, 30, "and 159.7-Hz ILW")
    reading("packagedNm", "1532", hybrid["wavelength_nm"], 1532, 30, "at 1,532 nm")
    reading("sbsMW", "9", data["sbs_laser"]["output_power_mW"], 9, 446, "delivering 9 mW")
    reading("coilM", "4", coil["length_m"], 4, 386, "The 4-m coil resonator")
    reading("coilQ", "28000000", coil["loaded_Q"], 28000000, 386, "loaded Q of 28 million")
    reading("fsrMHz", "48", coil["fsr_MHz"], 48, 387, "its 48-MHz FSR")
    reading("slopesMHzPerV", "(14/100, 53/100)", coil["error_signal_slopes_MHz_per_V"],
            "0.14-0.53", 387, "slopes of 0.14–0.53 MHz V−1")
    reading("vernierQAtNm", "(1650000, 1550)", (rings["loaded_Q"], rings["at_wavelength_nm"]),
            (1650000, 1550), 371, "loaded Q’s of 1.65 million at\n1,550 nm,")
    reading("spacingUm", "25", thermal["winding_spacing_um"], 25, 398, "25-µm centre-to-centre")
    reading("crossoverHz", "835", thermal["nu_c_hz_approx"], 835, 400, "νc ≈ 835 Hz")
    if not all(isinstance(noise[k], str) for k in ("ectl_trn_approach", "suppression")):
        raise ValueError("expected textual noise reports")
    reading("trnBandHz", "(2000, 50000)", noise["ectl_trn_approach"].split(",")[0],
            "approaches the estimated TRN limit of the 4-m coil resonator between 2 kHz and 50 kHz offset",
            393, "between 2 kHz and 50 kHz offset")
    orders, _, offset = noise["suppression"].partition(" of magnitude of frequency-noise reduction near the ")
    reading("nearHz", "100", offset.split(";")[0], "100-Hz Fourier frequency offset (stabilized ECTL)",
            392, "near the 100-Hz Fourier frequency offset")
    reading("approxOrders", "6", orders,
            "approximately 6 orders", 391, "achieved approximately 6 orders of")

    names = [line.strip().split(" : ")[0] for line in fields if line.strip()]
    if sorted(names) != sorted(checked) or len([a for a in assignments if a.strip()]) != len(checked):
        raise ValueError("Report field coverage mismatch")


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--audit"); a = ap.parse_args()
    errs = []
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        errs.append("lean-toolchain is not leanprover/lean4:v4.36.0")
    lake = (ROOT / "lakefile.toml").read_text()
    papers = []
    for collection in ("arxiv", "nature"):
        directory = ROOT / "papers" / collection
        if directory.exists():
            papers.extend(sorted(directory.iterdir()))
    if not papers: errs.append("no papers")
    yaml_ax = {}
    for d in papers:
        pid = d.name
        y = d / "formalization.yaml"
        if not y.exists() or not (d / "README.md").exists():
            errs.append(f"{pid}: missing formalization.yaml or README.md"); continue
        t = y.read_text()
        if yaml_field(t, "version") != "v0.4": errs.append(f"{pid}: version != v0.4")
        if d.parent.name == "nature":
            doi = "10.1038/" + pid
            src = d / "source"
            metrics = json.loads((src / "metrics.json").read_bytes())
            if yaml_field(t, "doi") != doi or metrics["paper"]["doi"] != doi:
                errs.append(f"{pid}: DOI mismatch")
            root = d / "lean" / f'{yaml_field(t, "lean_library")}.lean'
            if not root.exists():
                errs.append(f"{pid}: missing library root")
                continue
            lean = root.read_text()
            if root.stem == "NatureLasers":
                try:
                    check_laser_precision(src, metrics, lean)
                except (KeyError, TypeError, ValueError) as error:
                    errs.append(f"{pid}: laser report check failed: {error}")
                names = re.findall(r"^theorem (\w+)", lean, re.M)
                try:
                    check_laser_receipt(d, names)
                except (KeyError, TypeError, ValueError, OSError) as error:
                    errs.append(f"{pid}: laser receipt check failed: {error}")
                expected_prints = [f"#print axioms NatureLasers.{n}" for n in names]
                if not names or (d / "PrintAxioms.lean").read_text().splitlines() != [
                    "import NatureLasers", *expected_prints
                ]:
                    errs.append(f"{pid}: theorem audit list mismatch")
            for key, filename, expected in (
                ("pdfSha256", pid + ".pdf", metrics["source_pdf"]["sha256"]),
                ("metricsSha256", "metrics.json", None),
                (None, "paper_text.txt", metrics["extractions"]["paper_text_layout.txt_sha256"]),
                (None, "paper_text_flow.txt", metrics["extractions"]["paper_text_flow.txt_sha256"]),
            ):
                digest = hashlib.sha256((src / filename).read_bytes()).hexdigest()
                if expected is not None and expected != digest:
                    errs.append(f"{pid}: {filename} differs from metrics")
                if key and f'def {key} : String := "{digest}"' not in lean.splitlines():
                    errs.append(f"{pid}: {key} mismatch")
        elif yaml_field(t, "arxiv") != pid: errs.append(f"{pid}: arxiv field mismatch")
        if yaml_field(t, "sorry_count") != "0": errs.append(f"{pid}: sorry_count != 0")
        lib = yaml_field(t, "lean_library")
        if not lib or f'name = "{lib}"' not in lake: errs.append(f"{pid}: lean_library {lib} not in lakefile.toml")
        if lib and not (d / "lean" / f"{lib}.lean").exists(): errs.append(f"{pid}: lean/{lib}.lean missing")
        ax = yaml_axioms(t)
        if ax is None or not ax <= ALLOWED: errs.append(f"{pid}: status.axioms {ax} not within allow-list")
        yaml_ax[lib] = ax
        for f in (d / "lean").rglob("*.lean"):
            src = f.read_text(); code = COMMENT.sub("", src)
            for m in BANNED.finditer(code):
                errs.append(f"{f.relative_to(ROOT)}: banned token {m.group(0).strip()!r}")
            own = {lib} | {q.stem for q in (d / "lean").glob("*.lean")}
            for imp in re.findall(r"^import\s+(\S+)", src, re.M):
                if not (imp.startswith("Mathlib") or imp in ("Lean", "Std") or imp.split(".")[0] in (*own, *SHARED_ROOTS)
                        or imp.split(".")[0] in EXTERNAL_ROOTS):
                    errs.append(f"{f.relative_to(ROOT)}: disallowed import {imp}")
    if a.audit:
        log = pathlib.Path(a.audit).read_text()
        if "paper-axiom-audit OK" not in log: errs.append("axiom audit did not report OK")
        seen = {}
        for lib, cnt, axs in re.findall(r"AUDIT (\S+) decls=(\d+) axioms=\[([^\]]*)\]", log):
            seen[lib] = set(filter(None, axs.split(",")))
        for lib, ax in yaml_ax.items():
            if lib not in seen: errs.append(f"{lib}: missing from axiom audit")
            elif ax is not None and seen[lib] != ax: errs.append(f"{lib}: audit axioms {sorted(seen[lib])} != yaml {sorted(ax)}")
    for e in errs: print("ERROR:", e)
    print(f"check_repo: {len(papers)} papers, {len(errs)} errors")
    sys.exit(1 if errs else 0)

if __name__ == "__main__":
    main()
