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

def check_laser_precision(src, metrics, lean):
    """Cross-check the eight line-indexed readings, including units and precision."""
    data = metrics["targets"]["T4_device_metrics"]
    anchors = data["reporting_precision"]
    if anchors["source"] != "paper_text_flow.txt":
        raise ValueError("unexpected precision source")
    flow = (src / anchors["source"]).read_text().split("\n")
    fields = lean.splitlines()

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
            if not 1 <= line <= len(flow):
                raise ValueError(f"{name}: invalid source line {line}")
            source_line = flow[line - 1]
            if device == "unpackaged_ectl" and section == "abstract":
                source_line = source_line.replace("–", "-")
            if not (re.search(r"(?<![0-9.])" + re.escape(text), source_line)
                    and f"  {name} : Printed {line} {typ}" in fields
                    and f"  {name} := ⟨{value}⟩" in fields):
                raise ValueError(f"{name}: source, JSON and Lean disagree at line {line}")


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
                    errs.append(f"{pid}: precision check failed: {error}")
                names = re.findall(r"^theorem (\w+)", lean, re.M)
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
