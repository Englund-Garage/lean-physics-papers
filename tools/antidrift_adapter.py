#!/usr/bin/env python3
"""Public-safe anti-drift adapter for lean-physics-papers.

Maps each paper's formalization.yaml into a locator-and-hash manifest that
matches the Golden Library / axiomatic-world-model anti-drift formats.
Generated records carry source locators (DOI, arXiv, equation, section) and
SHA-256 digests. Raw paper prose is rejected.

Optional statement-freeze verification runs only when a repo-level or
per-paper freeze.lock.json is present, so unlocked papers stay valid.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST_SCHEMA = "antidrift-paper-manifest-v1"
LOCK_SCHEMA = "antidrift-freeze-lock-v1"
RULING_SCHEMA = "antidrift-rulings-v1"
HASH_RE = re.compile(r"^[0-9a-f]{64}$")
KINDS = {"axiom", "def", "theorem", "opaque", "quot", "inductive", "ctor", "recursor"}
RULING_FIELDS = (
    "schema_version",
    "declaration",
    "old_hash",
    "new_hash",
    "reason",
    "recommended_option",
    "chosen_option",
)
OPTIONAL_RULING_FIELDS = ("paper_id",)
PAPER_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*$")
AMBIGUOUS_SENTINEL: dict[str, str] = {"__ambiguous__": "1"}
REMOVED = "removed"
MAX_RAW_TEXT = 400
MAX_LOCATOR = 240
FORBIDDEN_MANIFEST_KEYS = {
    "claim",
    "notes",
    "text",
    "excerpt",
    "prose",
    "quote",
    "description",
    "title",
    "body",
    "full_text",
    "raw_text",
}
RAW_TEXT_KEYS = {
    "claim",
    "notes",
    "text",
    "excerpt",
    "prose",
    "quote",
    "description",
    "body",
    "full_text",
    "raw_text",
    "divergences",
}
LOCATOR_RE = re.compile(
    r"(?:"
    r"[Aa]rXiv:\s*\d{4}\.\d{4,5}(?:v\d+)?"
    r"|[Dd]oi:\s*10\.\d{4,9}/\S+"
    r"|10\.\d{4,9}/[-._;()/:A-Za-z0-9]+"
    r"|Suppl(?:ementary)?\.?\s*Note\s*\d+"
    r"|Main\s+Eqs?\.?\s*\([^)]+\)"
    r"|Eqs?\.?\s*\([^)]+\)(?:\s*,\s*\([^)]+\))*(?:\s*[–-]\s*\([^)]+\))?"
    r"|Eqs?\.?\s*\d+(?:\s*[–-]\s*\d+)?"
    r"|\(S\d+[a-z]?\)"
    r"|Secs?\.?\s*[IVXLC]+(?:\.[A-Z0-9]+)?"
    r"|Secs?\.?\s*\d+(?:\.\d+)*"
    r"|Appendix\s+[A-Z]"
    r"|Apps?\.?\s*[A-F](?:\.\d+)?"
    r"|Conjecture\s+\d+"
    r"|Claims?\s+\d+(?:\s*[–-]\s*\d+)?"
    r"|(?:Theorem|Lemma|Proposition|Corollary|Definition|Remark|Fig(?:ure)?|Table)\s+[A-Z0-9]+(?:\.\d+)*"
    r"|p\.\s*\d+"
    r")"
)
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s+)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(theorem|lemma|def|abbrev|opaque|axiom|inductive|structure|class)\s+"
    r"([^\s:({\[]+)",
    re.M,
)
SCOPE_CMD_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable)\s+)*(namespace|section|end)\b(?:\s+([^\s]+))?(?:\s|$)",
    re.M,
)
KIND_MAP = {
    "theorem": "theorem",
    "lemma": "theorem",
    "def": "def",
    "abbrev": "def",
    "opaque": "opaque",
    "axiom": "axiom",
    "inductive": "inductive",
    "structure": "inductive",
    "class": "inductive",
}


class AdapterError(Exception):
    """Fail-closed adapter error."""


def sha256_hex(data: str | bytes) -> str:
    if isinstance(data, str):
        data = data.encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def _read_text_fail_closed(path: pathlib.Path, label: str) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except (UnicodeDecodeError, OSError) as exc:
        raise AdapterError(f"{label}: unreadable file {path}: {exc}") from exc


def _strip_comment(line: str) -> str:
    in_single = False
    in_double = False
    out: list[str] = []
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_double:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(line[i + 1])
                i += 2
                continue
            if ch == '"':
                in_double = False
            i += 1
            continue
        if in_single:
            out.append(ch)
            if ch == "'" and i + 1 < n and line[i + 1] == "'":
                out.append("'")
                i += 2
                continue
            if ch == "'":
                in_single = False
            i += 1
            continue
        prev_is_sep = i == 0 or line[i - 1] in (" ", "\t", "[", ",", ":")
        if ch == '"' and prev_is_sep:
            in_double = True
            out.append(ch)
            i += 1
            continue
        if ch == "'" and prev_is_sep:
            in_single = True
            out.append(ch)
            i += 1
            continue
        if ch == "#" and (i == 0 or line[i - 1] in (" ", "\t")):
            break
        out.append(ch)
        i += 1
    return "".join(out).rstrip()


def _parse_scalar(raw: str) -> Any:
    s = raw.strip()
    if s == "" or s in {"null", "Null", "~"}:
        return None if s else ""
    if s == "[]":
        return []
    if s == "{}":
        return {}
    if s.startswith('"') and s.endswith('"') and len(s) >= 2:
        inner = s[1:-1]
        return inner.replace('\\"', '"').replace("\\\\", "\\")
    if s.startswith("'") and s.endswith("'") and len(s) >= 2:
        return s[1:-1].replace("''", "'")
    if s in {"true", "True"}:
        return True
    if s in {"false", "False"}:
        return False
    if re.fullmatch(r"-?\d+", s):
        return int(s)
    return s


def load_yaml(text: str) -> Any:
    """Indent-based YAML subset loader for formalization.yaml files."""
    rows: list[tuple[int, str]] = []
    for raw in text.splitlines():
        line = _strip_comment(raw)
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip(" "))
        rows.append((indent, line.strip()))

    def parse_block(index: int, min_indent: int) -> tuple[Any, int]:
        if index >= len(rows) or rows[index][0] < min_indent:
            return {}, index
        block_indent = rows[index][0]
        if rows[index][1].startswith("- "):
            items: list[Any] = []
            while index < len(rows) and rows[index][0] == block_indent and rows[index][1].startswith("- "):
                item_text = rows[index][1][2:]
                index += 1
                if item_text.endswith(":") and ": " not in item_text:
                    key = item_text[:-1].strip()
                    if index < len(rows) and rows[index][0] > block_indent:
                        child, index = parse_block(index, rows[index][0])
                    else:
                        child = {}
                    items.append({key: child})
                elif ": " in item_text or item_text.endswith(":"):
                    mapping: dict[str, Any] = {}
                    key, _, rest = item_text.partition(":")
                    key = key.strip()
                    rest = rest.strip()
                    if rest:
                        mapping[key] = _parse_scalar(rest)
                    elif index < len(rows) and rows[index][0] > block_indent:
                        child, index = parse_block(index, rows[index][0])
                        mapping[key] = child
                    else:
                        mapping[key] = {}
                    if index < len(rows) and rows[index][0] > block_indent and not rows[index][1].startswith("- "):
                        child_indent = rows[index][0]
                        while index < len(rows) and rows[index][0] == child_indent and not rows[index][1].startswith("- "):
                            nested_key, _, nested_rest = rows[index][1].partition(":")
                            nested_key = nested_key.strip()
                            nested_rest = nested_rest.strip()
                            index += 1
                            if nested_rest:
                                mapping[nested_key] = _parse_scalar(nested_rest)
                            elif index < len(rows) and (
                                rows[index][0] > child_indent
                                or (rows[index][0] == child_indent and rows[index][1].startswith("- "))
                            ):
                                child, index = parse_block(index, rows[index][0])
                                mapping[nested_key] = child
                            else:
                                mapping[nested_key] = {}
                        if index < len(rows) and rows[index][0] > block_indent:
                            raise AdapterError(f"YAML indentation error near {rows[index][1]!r}")
                    items.append(mapping)
                else:
                    items.append(_parse_scalar(item_text))
            return items, index

        mapping = {}
        while index < len(rows) and rows[index][0] == block_indent and not rows[index][1].startswith("- "):
            key, _, rest = rows[index][1].partition(":")
            key = key.strip()
            rest = rest.strip()
            index += 1
            if rest:
                mapping[key] = _parse_scalar(rest)
            elif index < len(rows) and (
                rows[index][0] > block_indent
                or (rows[index][0] == block_indent and rows[index][1].startswith("- "))
            ):
                child, index = parse_block(index, rows[index][0])
                mapping[key] = child
            else:
                mapping[key] = {}
        return mapping, index

    if not rows:
        return {}
    value, end_idx = parse_block(0, rows[0][0])
    if end_idx < len(rows):
        raise AdapterError(f"YAML indentation error near {rows[end_idx][1]!r}")
    return value


def _walk_strings(obj: Any, path: str = "") -> list[tuple[str, str, str]]:
    found: list[tuple[str, str, str]] = []
    if isinstance(obj, dict):
        for key, value in obj.items():
            child = f"{path}.{key}" if path else str(key)
            found.extend(_walk_strings(value, child))
    elif isinstance(obj, list):
        for i, value in enumerate(obj):
            found.extend(_walk_strings(value, f"{path}[{i}]"))
    elif isinstance(obj, str):
        key = path.rsplit(".", 1)[-1]
        key = re.sub(r"\[\d+\]$", "", key)
        found.append((path, key, obj))
    return found


def guard_raw_text(obj: Any, label: str) -> None:
    for path, key, value in _walk_strings(obj):
        if key in RAW_TEXT_KEYS and len(value) > MAX_RAW_TEXT:
            raise AdapterError(
                f"{label}: oversized raw-text field {path} ({len(value)} > {MAX_RAW_TEXT})"
            )
        if len(value) > MAX_RAW_TEXT and key not in {"url", "license_url", "id"}:
            raise AdapterError(
                f"{label}: oversized raw-text field {path} ({len(value)} > {MAX_RAW_TEXT})"
            )


def extract_locators(*parts: Any) -> list[str]:
    found: list[str] = []
    seen: set[str] = set()
    for part in parts:
        if part is None:
            continue
        text = str(part)
        for match in LOCATOR_RE.finditer(text):
            loc = re.sub(r"\s+", " ", match.group(0)).strip(" .,;")
            key = loc.lower()
            if key not in seen:
                seen.add(key)
                found.append(loc)
    return found


def paper_source(meta: dict[str, Any], paper_id: str) -> dict[str, str]:
    sources = meta.get("sources") or []
    src = sources[0] if sources and isinstance(sources[0], dict) else {}
    arxiv = str(src.get("arxiv") or "").strip()
    version = str(src.get("arxiv_version") or "").strip()
    doi = str(src.get("doi") or "").strip()
    if arxiv and version:
        if re.fullmatch(r"\d+", version):
            version = f"v{version}"
        elif not re.fullmatch(r"[Vv]\d+", version):
            raise AdapterError(f"{paper_id}: invalid arxiv_version {version!r}")
        else:
            version = f"v{version[1:]}"
    locator = f"arXiv:{arxiv}{version}" if arxiv else ""
    if doi:
        locator = f"{locator} doi:{doi}" if locator else f"doi:{doi}"
    if not locator:
        raise AdapterError(f"{paper_id}: missing source locator (arXiv or DOI)")
    if len(locator) > MAX_LOCATOR:
        raise AdapterError(f"{paper_id}: source locator exceeds {MAX_LOCATOR} characters")
    record = {"locator": locator, "sha256": sha256_hex(locator)}
    if arxiv:
        record["arxiv"] = arxiv
    if doi:
        record["doi"] = doi
    return record


def split_lean_names(claim: dict[str, Any]) -> list[str]:
    names: list[str] = []
    for key in ("decl_or_module", "module"):
        raw = claim.get(key)
        if not raw:
            continue
        for part in str(raw).split(","):
            name = part.strip()
            if name and name not in names:
                names.append(name)
    return names


def claim_id(claim: dict[str, Any], index: int) -> str:
    names = split_lean_names(claim)
    if names:
        return names[0]
    if claim.get("claim_number") is not None:
        return f"claim-{claim['claim_number']}"
    return f"claim-{index + 1}"


def normalize_divergences(raw: Any, paper_dir: pathlib.Path, paper_id: str) -> list[dict[str, str]]:
    readme = paper_dir / "README.md"
    if raw is None or raw == "":
        raise AdapterError(f"{paper_id}: fidelity.divergences is missing")
    if isinstance(raw, str):
        text = raw.strip()
        if not text:
            raise AdapterError(f"{paper_id}: fidelity.divergences is empty")
        if len(text) > MAX_RAW_TEXT:
            raise AdapterError(f"{paper_id}: oversized raw-text field fidelity.divergences")
        if not re.fullmatch(
            r"(?:[Ss]ee\s+)?README\.md(?:\s*[,#:]\s*[Ff]ormalization[- ][Nn]otes)?\.?",
            text,
        ):
            raise AdapterError(
                f"{paper_id}: fidelity.divergences string must point to README.md Formalization Notes or use structured {{locator, sha256}} entries"
            )
        if not readme.exists():
            raise AdapterError(f"{paper_id}: fidelity.divergences points to missing README.md")
        readme_text = _read_text_fail_closed(readme, paper_id)
        if not re.search(r"^#+\s+formalization\s+notes\b", readme_text, re.I | re.M):
            raise AdapterError(
                f"{paper_id}: README.md missing Formalization Notes section referenced by fidelity.divergences"
            )
        locator = f"papers/arxiv/{paper_id}/README.md#formalization-notes"
        return [{"locator": locator, "sha256": sha256_hex(readme_text)}]
    if isinstance(raw, list):
        out: list[dict[str, str]] = []
        for i, item in enumerate(raw):
            if not isinstance(item, dict):
                raise AdapterError(f"{paper_id}: fidelity.divergences[{i}] must be an object")
            locator = item.get("locator")
            if not isinstance(locator, str) or not locator.strip():
                raise AdapterError(f"{paper_id}: fidelity.divergences[{i}] missing locator")
            locator = locator.strip()
            if len(locator) > MAX_LOCATOR:
                raise AdapterError(f"{paper_id}: divergence locator exceeds {MAX_LOCATOR} characters")
            if "sha256" not in item:
                raise AdapterError(f"{paper_id}: fidelity.divergences[{i}] missing locator/hash")
            digest = item.get("sha256")
            if not isinstance(digest, str) or not HASH_RE.fullmatch(digest):
                raise AdapterError(f"{paper_id}: fidelity.divergences[{i}] missing or malformed hash")
            extra = set(item) - {"locator", "sha256"}
            if extra & RAW_TEXT_KEYS or extra:
                raise AdapterError(
                    f"{paper_id}: fidelity.divergences[{i}] has malformed metadata keys {sorted(extra)}"
                )
            out.append({"locator": locator, "sha256": digest})
        return out
    raise AdapterError(f"{paper_id}: malformed divergence metadata")


def convert_paper(paper_dir: pathlib.Path) -> dict[str, Any]:
    paper_id = paper_dir.name
    yaml_path = paper_dir / "formalization.yaml"
    if not yaml_path.exists():
        raise AdapterError(f"{paper_id}: missing formalization.yaml")
    meta = load_yaml(_read_text_fail_closed(yaml_path, paper_id))
    if not isinstance(meta, dict):
        raise AdapterError(f"{paper_id}: formalization.yaml must be a mapping")
    guard_raw_text(meta, paper_id)

    source = paper_source(meta, paper_id)
    status = meta.get("status") or {}
    if not isinstance(status, dict):
        raise AdapterError(f"{paper_id}: status must be a mapping")
    axioms = status.get("axioms") or []
    if not isinstance(axioms, list) or not axioms:
        raise AdapterError(f"{paper_id}: status.axioms must be a non-empty list")
    claims_in = status.get("claims") or []
    if not isinstance(claims_in, list) or not claims_in:
        raise AdapterError(f"{paper_id}: status.claims must be a non-empty list")

    claims_out: list[dict[str, Any]] = []
    for i, claim in enumerate(claims_in):
        if not isinstance(claim, dict):
            raise AdapterError(f"{paper_id}: status.claims[{i}] must be an object")
        explicit_locator = claim.get("locator") or claim.get("source_locator")
        claim_text = claim.get("claim")
        if claim_text is not None and not isinstance(claim_text, str):
            raise AdapterError(f"{paper_id}: status.claims[{i}] claim must be a string")
        if isinstance(claim_text, str) and len(claim_text) > MAX_RAW_TEXT:
            raise AdapterError(f"{paper_id}: oversized raw-text field status.claims[{i}].claim")
        if "locator" in claim and not str(claim.get("locator") or "").strip():
            raise AdapterError(f"{paper_id}: status.claims[{i}] missing locator")
        claim_num = claim.get("claim_number")
        refs = extract_locators(
            explicit_locator,
            claim_text,
            claim.get("decl_or_module"),
            claim.get("module"),
            f"Claim {claim_num}" if claim_num is not None else None,
        )
        if explicit_locator:
            locator = str(explicit_locator).strip()
            if not LOCATOR_RE.search(locator):
                raise AdapterError(
                    f"{paper_id}: status.claims[{i}] explicit locator must include a citation/equation/section reference"
                )
        elif refs:
            locator = f"{source['locator']} | {'; '.join(refs)}"
        elif source.get("locator"):
            # Paper-level arXiv/DOI is a valid locator when the claim text has no equation ref.
            locator = source["locator"]
        else:
            locator = ""
        if not locator:
            raise AdapterError(f"{paper_id}: status.claims[{i}] missing locator")
        if len(locator) > MAX_LOCATOR:
            raise AdapterError(f"{paper_id}: status.claims[{i}] locator exceeds {MAX_LOCATOR} characters")
        if "sha256" in claim or "claim_sha256" in claim:
            explicit_hash = claim.get("sha256") if "sha256" in claim else claim.get("claim_sha256")
            if not isinstance(explicit_hash, str) or not HASH_RE.fullmatch(explicit_hash):
                raise AdapterError(f"{paper_id}: status.claims[{i}] missing or malformed hash")
            if isinstance(claim_text, str) and claim_text.strip():
                expected_hash = sha256_hex(claim_text.strip())
                if explicit_hash != expected_hash:
                    raise AdapterError(
                        f"{paper_id}: status.claims[{i}] explicit hash does not match claim text"
                    )
            claim_hash = explicit_hash
        elif isinstance(claim_text, str) and claim_text.strip():
            claim_hash = sha256_hex(claim_text.strip())
        else:
            raise AdapterError(f"{paper_id}: status.claims[{i}] missing locator/hash")
        status_value = str(claim.get("status") or "").strip()
        if not status_value:
            raise AdapterError(f"{paper_id}: status.claims[{i}] missing status")
        claims_out.append(
            {
                "id": claim_id(claim, i),
                "lean_names": split_lean_names(claim),
                "status": status_value,
                "claim_sha256": claim_hash,
                "source": {"locator": locator, "sha256": sha256_hex(locator)},
            }
        )

    fidelity = meta.get("fidelity") or {}
    if not isinstance(fidelity, dict):
        raise AdapterError(f"{paper_id}: fidelity must be a mapping")
    divergences = normalize_divergences(fidelity.get("divergences"), paper_dir, paper_id)
    library = ((meta.get("project") or {}) if isinstance(meta.get("project"), dict) else {}).get(
        "lean_library"
    )
    if not library:
        raise AdapterError(f"{paper_id}: missing project.lean_library")

    manifest = {
        "schema_version": MANIFEST_SCHEMA,
        "hash_algorithm": "sha256",
        "paper_id": paper_id,
        "lean_library": str(library),
        "source": source,
        "axioms": [str(a) for a in axioms],
        "claims": claims_out,
        "divergences": divergences,
    }
    validate_manifest(manifest, paper_id)
    return manifest


def _forbid_keys(obj: Any, label: str) -> None:
    if isinstance(obj, dict):
        bad = set(obj) & FORBIDDEN_MANIFEST_KEYS
        if bad:
            raise AdapterError(f"{label}: generated manifest carries forbidden keys {sorted(bad)}")
        for value in obj.values():
            _forbid_keys(value, label)
    elif isinstance(obj, list):
        for value in obj:
            _forbid_keys(value, label)
    elif isinstance(obj, str) and len(obj) > MAX_LOCATOR:
        raise AdapterError(f"{label}: generated manifest string exceeds locator limit")


def validate_manifest(manifest: dict[str, Any], label: str) -> None:
    _forbid_keys(manifest, label)
    if manifest.get("schema_version") != MANIFEST_SCHEMA:
        raise AdapterError(f"{label}: schema_version must be {MANIFEST_SCHEMA}")
    if manifest.get("hash_algorithm") != "sha256":
        raise AdapterError(f"{label}: hash_algorithm must be sha256")
    source = manifest.get("source")
    if not isinstance(source, dict) or not source.get("locator") or not HASH_RE.fullmatch(
        str(source.get("sha256") or "")
    ):
        raise AdapterError(f"{label}: source missing locator/hash")
    claims = manifest.get("claims")
    if not isinstance(claims, list) or not claims:
        raise AdapterError(f"{label}: claims must be a non-empty array")
    seen_claim_ids: set[str] = set()
    for i, claim in enumerate(claims):
        src = claim.get("source") if isinstance(claim, dict) else None
        if not isinstance(claim, dict) or not isinstance(src, dict):
            raise AdapterError(f"{label}: claims[{i}] malformed")
        cid = claim.get("id")
        if not isinstance(cid, str) or not cid:
            raise AdapterError(f"{label}: claims[{i}] missing id")
        if cid in seen_claim_ids:
            raise AdapterError(f"{label}: duplicate claim id {cid!r}")
        seen_claim_ids.add(cid)
        if not src.get("locator") or not HASH_RE.fullmatch(str(src.get("sha256") or "")):
            raise AdapterError(f"{label}: claims[{i}] missing locator/hash")
        if not HASH_RE.fullmatch(str(claim.get("claim_sha256") or "")):
            raise AdapterError(f"{label}: claims[{i}] missing locator/hash")
    divergences = manifest.get("divergences")
    if not isinstance(divergences, list):
        raise AdapterError(f"{label}: divergences must be an array")
    for i, item in enumerate(divergences):
        if (
            not isinstance(item, dict)
            or not item.get("locator")
            or not HASH_RE.fullmatch(str(item.get("sha256") or ""))
        ):
            raise AdapterError(f"{label}: divergences[{i}] missing locator/hash")


def iter_papers(root: pathlib.Path) -> list[pathlib.Path]:
    papers = root / "papers" / "arxiv"
    if not papers.exists():
        return []
    return sorted(p for p in papers.iterdir() if p.is_dir() and (p / "formalization.yaml").exists())


def convert_repo(root: pathlib.Path) -> list[dict[str, Any]]:
    papers = iter_papers(root)
    if not papers:
        raise AdapterError("no papers with formalization.yaml")
    return [convert_paper(p) for p in papers]


def _strip_lean_comments(text: str, *, mask_literals: bool = False) -> str:
    """Blank Lean ``--`` and nested ``/- ... -/`` comments while preserving offsets.

    When ``mask_literals`` is true, string and char literals are also blanked with spaces
    (preserving newlines and length) so quoted text never matches declarations or scopes.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if text.startswith("/-", i):
                block_depth += 1
                out.extend((" ", " "))
                i += 2
                continue
            if text.startswith("-/", i):
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if in_str:
            if mask_literals:
                out.append("\n" if ch == "\n" else " ")
            else:
                out.append(ch)
            if ch == "\\" and i + 1 < n:
                nxt = text[i + 1]
                if mask_literals:
                    out.append("\n" if nxt == "\n" else " ")
                else:
                    out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if text.startswith("--", i):
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if text.startswith("/-", i):
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" " if mask_literals else ch)
            i += 1
            continue
        if ch == "'" and i + 1 < n:
            if text[i + 1] == "\\" and i + 3 < n and text[i + 3] == "'":
                out.append("    " if mask_literals else text[i : i + 4])
                i += 4
                continue
            if i + 2 < n and text[i + 2] == "'" and text[i + 1] not in ("'", "\n"):
                out.append("   " if mask_literals else text[i : i + 3])
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _normalize_source(text: str) -> str:
    return re.sub(r"\s+", " ", _strip_lean_comments(text)).strip()


def _pop_scope(stack: list[tuple[str, list[str]]], end_target: str | None) -> None:
    if not stack:
        return
    if not end_target:
        stack.pop()
        return
    target_segs = [s for s in end_target.split(".") if s]
    candidate = [(k, list(segs)) for k, segs in stack]
    while target_segs and candidate:
        kind, segs = candidate[-1]
        if segs == target_segs:
            candidate.pop()
            stack[:] = candidate
            return
        if len(segs) > len(target_segs) and segs[-len(target_segs) :] == target_segs:
            del segs[-len(target_segs) :]
            stack[:] = candidate
            return
        if len(target_segs) > len(segs) and target_segs[-len(segs) :] == segs:
            candidate.pop()
            del target_segs[-len(segs) :]
            continue
        candidate.pop()


def _build_paper_index(
    paper_dir: pathlib.Path,
) -> tuple[dict[str, dict[str, str]], dict[str, dict[str, str]], dict[str, dict[str, str]]]:
    exact: dict[str, dict[str, str]] = {}
    short_map: dict[str, dict[str, str]] = {}
    modules: dict[str, dict[str, str]] = {}
    lean_root = paper_dir / "lean"
    if not lean_root.exists():
        return exact, short_map, modules
    for path in sorted(lean_root.rglob("*.lean")):
        text = _read_text_fail_closed(path, paper_dir.name)
        cleaned = _strip_lean_comments(text)
        scan_text = _strip_lean_comments(text, mask_literals=True)
        module_name = path.stem
        modules[module_name] = {
            "kind": "def",
            "type_text": _normalize_source(text),
            "value_text": "",
            "path": str(path),
        }
        decl_matches = list(DECL_RE.finditer(scan_text))
        scope_matches = list(SCOPE_CMD_RE.finditer(scan_text))
        events: list[tuple[int, int, str, Any]] = []
        for idx_s, sm in enumerate(scope_matches):
            events.append((sm.start(), 0, "scope", sm))
        for idx_d, dm in enumerate(decl_matches):
            events.append((dm.start(), 1, "decl", (idx_d, dm)))
        events.sort(key=lambda item: (item[0], item[1]))
        stack: list[tuple[str, list[str]]] = []
        for _, _, ev_kind, payload in events:
            if ev_kind == "scope":
                cmd, tgt = payload.group(1), payload.group(2)
                if cmd == "namespace" and tgt:
                    stack.append(("ns", [s for s in tgt.split(".") if s]))
                elif cmd == "section":
                    stack.append(("sec", [s for s in (tgt or "").split(".") if s]))
                elif cmd == "end":
                    _pop_scope(stack, tgt)
                continue
            i, match = payload
            kind_word, raw_name = match.group(1), match.group(2)
            start = match.start()
            end = decl_matches[i + 1].start() if i + 1 < len(decl_matches) else len(cleaned)
            body = cleaned[start:end]
            type_text = body
            value_text = ""
            split = re.search(r":=|\bby\b", body)
            if split:
                type_text = body[: split.start()]
                value_text = body[split.start() :]
            ns_prefix = ".".join(seg for k, segs in stack if k == "ns" for seg in segs)
            if raw_name.startswith("_root_."):
                fqn = raw_name[7:]
            elif ns_prefix:
                fqn = f"{ns_prefix}.{raw_name}"
            else:
                fqn = raw_name
            record = {
                "kind": KIND_MAP.get(kind_word, "def"),
                "type_text": re.sub(r"\s+", " ", type_text).strip(),
                "value_text": re.sub(r"\s+", " ", value_text).strip(),
                "path": str(path),
            }
            if fqn in exact:
                exact[fqn] = AMBIGUOUS_SENTINEL
            else:
                exact[fqn] = record
            short_nm = fqn.split(".")[-1]
            if short_nm in short_map:
                short_map[short_nm] = AMBIGUOUS_SENTINEL
            else:
                short_map[short_nm] = record
    return exact, short_map, modules


def index_lean(paper_dir: pathlib.Path) -> dict[str, dict[str, str]]:
    exact, _short_map, modules = _build_paper_index(paper_dir)
    out = dict(modules)
    for k, v in exact.items():
        if v is not AMBIGUOUS_SENTINEL:
            out[k] = v
    return out


def _resolve_in_paper(paper_dir: pathlib.Path, name: str) -> dict[str, str] | None:
    exact, short_map, modules = _build_paper_index(paper_dir)
    if name in exact:
        rec = exact[name]
        if rec is AMBIGUOUS_SENTINEL:
            raise AdapterError(f"{paper_dir.name}: ambiguous declaration {name!r}")
        return rec
    if "." not in name:
        if name in short_map:
            rec = short_map[name]
            if rec is AMBIGUOUS_SENTINEL:
                raise AdapterError(f"{paper_dir.name}: ambiguous short declaration name {name!r}")
            return rec
        if name in modules:
            return modules[name]
    return None


def hash_declaration(name: str, record: dict[str, str]) -> dict[str, Any]:
    kind = record["kind"]
    type_sha = sha256_hex(record["type_text"])
    value_sha = None if kind == "theorem" or not record["value_text"] else sha256_hex(record["value_text"])
    payload = json.dumps(
        ["decl", name, kind, type_sha, value_sha],
        separators=(",", ":"),
        ensure_ascii=False,
    )
    return {
        "name": name,
        "kind": kind,
        "status": "frozen",
        "type_sha256": type_sha,
        "value_sha256": value_sha,
        "decl_sha256": sha256_hex(payload),
    }


def emit_lock(
    paper_dir: pathlib.Path, manifest: dict[str, Any], *, include_paper_id: bool = False
) -> dict[str, Any]:
    decls: list[dict[str, Any]] = []
    seen: set[str] = set()
    for claim in manifest["claims"]:
        for name in claim["lean_names"]:
            if name in seen or name.startswith("("):
                continue
            record = _resolve_in_paper(paper_dir, name)
            if record is None:
                raise AdapterError(f"{paper_dir.name}: unresolvable Lean name {name!r} in emit_lock")
            seen.add(name)
            entry = hash_declaration(name, record)
            if include_paper_id:
                entry["paper_id"] = paper_dir.name
            decls.append(entry)
    if not decls:
        raise AdapterError(f"{paper_dir.name}: no resolvable Lean names to freeze")
    return {
        "schema_version": LOCK_SCHEMA,
        "hash_algorithm": "sha256",
        "declarations": decls,
    }


def validate_lock(data: Any, path: pathlib.Path) -> dict[tuple[str | None, str], dict[str, Any]]:
    if not isinstance(data, dict):
        raise AdapterError(f"{path} must be a JSON object")
    extra = set(data) - {"schema_version", "hash_algorithm", "declarations"}
    if extra:
        raise AdapterError(f"{path} has unexpected keys: {sorted(extra)}")
    if data.get("schema_version") != LOCK_SCHEMA:
        raise AdapterError(f"{path} schema_version must be {LOCK_SCHEMA}")
    if data.get("hash_algorithm") != "sha256":
        raise AdapterError(f"{path} hash_algorithm must be sha256")
    decls = data.get("declarations")
    if not isinstance(decls, list):
        raise AdapterError(f"{path} declarations must be an array")
    frozen: dict[tuple[str | None, str], dict[str, Any]] = {}
    for i, item in enumerate(decls):
        if not isinstance(item, dict):
            raise AdapterError(f"{path} declarations[{i}] must be an object")
        extra_item = set(item) - {
            "paper_id",
            "name",
            "kind",
            "status",
            "type_sha256",
            "value_sha256",
            "decl_sha256",
        }
        if extra_item:
            raise AdapterError(f"{path} declarations[{i}] has unexpected keys: {sorted(extra_item)}")
        paper_id = item.get("paper_id")
        if paper_id is not None and (not isinstance(paper_id, str) or not paper_id):
            raise AdapterError(f"{path} declarations[{i}] paper_id must be a non-empty string")
        name = item.get("name")
        if not isinstance(name, str) or not name:
            raise AdapterError(f"{path} declarations[{i}] needs a non-empty name")
        lock_key = (paper_id, name)
        if lock_key in frozen:
            raise AdapterError(f"{path} duplicates frozen declaration {name}")
        if item.get("kind") not in KINDS:
            raise AdapterError(f"{path} {name} has invalid kind {item.get('kind')!r}")
        if item.get("status") != "frozen":
            raise AdapterError(f"{path} {name} status must be frozen")
        for field in ("type_sha256", "decl_sha256"):
            if not isinstance(item.get(field), str) or not HASH_RE.fullmatch(item[field]):
                raise AdapterError(f"{path} {name} {field} must be a lowercase SHA-256 hex digest")
        if "value_sha256" not in item:
            raise AdapterError(f"{path} {name} missing required value_sha256")
        value_hash = item.get("value_sha256")
        if value_hash is not None and (
            not isinstance(value_hash, str) or not HASH_RE.fullmatch(value_hash)
        ):
            raise AdapterError(f"{path} {name} value_sha256 must be a lowercase SHA-256 hex digest")
        expected_payload = json.dumps(
            ["decl", name, item["kind"], item["type_sha256"], value_hash],
            separators=(",", ":"),
            ensure_ascii=False,
        )
        if sha256_hex(expected_payload) != item["decl_sha256"]:
            raise AdapterError(f"{path} {name} decl_sha256 does not match kind/type/value payload")
        frozen[lock_key] = item
    return frozen


def load_rulings(path: pathlib.Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    rulings: list[dict[str, Any]] = []
    text = _read_text_fail_closed(path, str(path))
    for lineno, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        try:
            item = json.loads(line)
        except json.JSONDecodeError as exc:
            raise AdapterError(f"{path}:{lineno}: invalid JSON: {exc}") from exc
        if not isinstance(item, dict):
            raise AdapterError(f"{path}:{lineno}: ruling must be a JSON object")
        extra = set(item) - (set(RULING_FIELDS) | set(OPTIONAL_RULING_FIELDS))
        if extra:
            raise AdapterError(f"{path}:{lineno}: unexpected keys {sorted(extra)}")
        missing = [field for field in RULING_FIELDS if field not in item]
        if missing:
            raise AdapterError(f"{path}:{lineno}: missing fields {missing}")
        if "schema_version" in item and item["schema_version"] != RULING_SCHEMA:
            raise AdapterError(f"{path}:{lineno}: schema_version must be {RULING_SCHEMA}")
        if "paper_id" in item and (not isinstance(item["paper_id"], str) or not item["paper_id"]):
            raise AdapterError(f"{path}:{lineno}: paper_id must be a non-empty string")
        if not isinstance(item["declaration"], str) or not item["declaration"]:
            raise AdapterError(f"{path}:{lineno}: declaration must be a non-empty string")
        if not HASH_RE.fullmatch(str(item["old_hash"])):
            raise AdapterError(f"{path}:{lineno} old_hash must be a lowercase SHA-256 hex digest")
        new_hash = item["new_hash"]
        if new_hash != REMOVED and not HASH_RE.fullmatch(str(new_hash)):
            raise AdapterError(f"{path}:{lineno} new_hash must be a SHA-256 hex digest or 'removed'")
        for field in ("reason", "recommended_option", "chosen_option"):
            if not isinstance(item[field], str) or not item[field].strip():
                raise AdapterError(f"{path}:{lineno}: {field} must be a non-empty string")
        rulings.append(item)
    return rulings


def matching_ruling(
    rulings: list[dict[str, Any]],
    declaration: str,
    old_hash: str,
    new_hash: str,
    *,
    paper_id: str | None = None,
) -> dict[str, Any] | None:
    for ruling in rulings:
        r_paper = ruling.get("paper_id")
        if r_paper is not None and paper_id is not None and r_paper != paper_id:
            continue
        if r_paper is not None and paper_id is None:
            continue
        if (
            ruling["declaration"] == declaration
            and ruling["old_hash"] == old_hash
            and ruling["new_hash"] == new_hash
        ):
            return ruling
    return None


def current_decl_hash(
    paper_dirs: list[pathlib.Path], name: str, paper_id: str | None = None
) -> dict[str, Any] | None:
    scoped_dirs = [p for p in paper_dirs if paper_id is None or p.name == paper_id]
    matches: list[dict[str, Any]] = []
    for paper_dir in scoped_dirs:
        record = _resolve_in_paper(paper_dir, name)
        if record is not None:
            matches.append(hash_declaration(name, record))
    if len(matches) > 1 and paper_id is None:
        raise AdapterError(f"ambiguous declaration {name!r} across multiple papers; scope with paper_id")
    return matches[0] if matches else None


def check_freeze_lock(
    lock_path: pathlib.Path,
    rulings_path: pathlib.Path,
    paper_dirs: list[pathlib.Path],
    *,
    extra_rulings_paths: list[pathlib.Path] | None = None,
) -> None:
    if not lock_path.exists():
        raise AdapterError(f"missing file: {lock_path}")
    try:
        lock = validate_lock(json.loads(_read_text_fail_closed(lock_path, str(lock_path))), lock_path)
    except json.JSONDecodeError as exc:
        raise AdapterError(f"invalid JSON in {lock_path}: {exc}") from exc
    rulings = list(load_rulings(rulings_path))
    for extra_path in extra_rulings_paths or ():
        paper_owner = extra_path.parent.parent.name
        for item in load_rulings(extra_path):
            r_paper = item.get("paper_id")
            if r_paper is not None and r_paper != paper_owner:
                raise AdapterError(
                    f"{extra_path}: paper_id {r_paper!r} does not match owning paper {paper_owner!r}"
                )
            scoped = dict(item)
            scoped.setdefault("paper_id", paper_owner)
            rulings.append(scoped)
    failures: list[str] = []
    single_paper_id = paper_dirs[0].name if len(paper_dirs) == 1 else None
    known_paper_ids = {p.name for p in paper_dirs}
    for (paper_id, name), frozen in lock.items():
        eff_paper_id = paper_id or single_paper_id
        if eff_paper_id is not None and eff_paper_id not in known_paper_ids:
            failures.append(
                f"frozen declaration references missing paper directory {eff_paper_id!r}: {name}"
            )
            continue
        current = current_decl_hash(paper_dirs, name, paper_id=eff_paper_id)
        old_hash = frozen["decl_sha256"]
        if current is None:
            if matching_ruling(rulings, name, old_hash, REMOVED, paper_id=eff_paper_id) is None:
                failures.append(f"frozen declaration removed without ruling: {name}")
            continue
        new_hash = current["decl_sha256"]
        if new_hash != old_hash:
            if matching_ruling(rulings, name, old_hash, new_hash, paper_id=eff_paper_id) is None:
                failures.append(
                    f"frozen declaration hash changed without ruling: {name} "
                    f"(old_hash={old_hash} new_hash={new_hash})"
                )
    if failures:
        raise AdapterError("freeze gate FAILED:\n  - " + "\n  - ".join(failures))


def discover_locks(root: pathlib.Path) -> list[tuple[pathlib.Path, pathlib.Path, list[pathlib.Path]]]:
    found: list[tuple[pathlib.Path, pathlib.Path, list[pathlib.Path]]] = []
    repo_lock = root / "antidrift" / "freeze.lock.json"
    papers = iter_papers(root)
    if repo_lock.exists():
        found.append((repo_lock, root / "antidrift" / "rulings.jsonl", papers))
    for paper in papers:
        lock = paper / "antidrift" / "freeze.lock.json"
        if lock.exists():
            found.append((lock, paper / "antidrift" / "rulings.jsonl", [paper]))
    return found


def check_repo_adapter(root: pathlib.Path) -> list[dict[str, Any]]:
    manifests = convert_repo(root)
    repo_lock = (root / "antidrift" / "freeze.lock.json").resolve()
    for lock_path, rulings_path, papers in discover_locks(root):
        extra = (
            [p / "antidrift" / "rulings.jsonl" for p in papers]
            if lock_path.resolve() == repo_lock
            else None
        )
        check_freeze_lock(lock_path, rulings_path, papers, extra_rulings_paths=extra)
    return manifests


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=ROOT)
    parser.add_argument("--check", action="store_true", help="convert, validate, and optionally freeze-check")
    parser.add_argument("--write", type=pathlib.Path, help="write generated manifests to this directory")
    parser.add_argument("--emit-lock", type=pathlib.Path, help="write a freeze.lock.json for one paper")
    parser.add_argument("--paper", help="paper id for --emit-lock")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    root = args.root.resolve()
    try:
        manifests: list[dict[str, Any]] = []
        if args.check:
            manifests = check_repo_adapter(root)
        elif args.write or not args.emit_lock:
            manifests = convert_repo(root)
        if args.write:
            args.write.mkdir(parents=True, exist_ok=True)
            for manifest in manifests:
                out = args.write / f"{manifest['paper_id']}.manifest.json"
                out.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.emit_lock:
            if not args.paper or not PAPER_ID_RE.fullmatch(args.paper) or args.paper in {".", ".."}:
                raise AdapterError("--emit-lock requires a valid single-segment --paper id")
            arxiv_root = (root / "papers" / "arxiv").resolve()
            paper_dir = (arxiv_root / args.paper).resolve()
            if not paper_dir.is_relative_to(arxiv_root) or paper_dir == arxiv_root:
                raise AdapterError(f"invalid --paper path: {args.paper}")
            manifest = convert_paper(paper_dir)
            lock = emit_lock(paper_dir, manifest)
            args.emit_lock.parent.mkdir(parents=True, exist_ok=True)
            args.emit_lock.write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8")
            if not args.check and not args.write:
                manifests = [manifest]
        print(f"antidrift adapter: {len(manifests)} papers, 0 errors")
        return 0
    except AdapterError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        print("antidrift adapter: FAILED")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
