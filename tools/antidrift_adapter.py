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
HASH_RE = re.compile(r"^[0-9a-f]{64}$")
KINDS = {"axiom", "def", "theorem", "opaque", "quot", "inductive", "ctor", "recursor"}
RULING_FIELDS = (
    "declaration",
    "old_hash",
    "new_hash",
    "reason",
    "recommended_option",
    "chosen_option",
)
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
    r"|p\.\s*\d+"
    r")"
)
DECL_RE = re.compile(
    r"^(?:noncomputable\s+|private\s+|protected\s+)*"
    r"(theorem|lemma|def|abbrev|opaque|axiom|inductive|structure|class)\s+"
    r"([^\s:({\[]+)",
    re.M,
)
COMMENT_RE = re.compile(r"/-.*?-/|--[^\n]*", re.S)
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


def _strip_comment(line: str) -> str:
    in_single = in_double = False
    out = []
    i = 0
    while i < len(line):
        ch = line[i]
        if ch == "'" and not in_double:
            in_single = not in_single
        elif ch == '"' and not in_single:
            in_double = not in_double
        elif ch == "#" and not in_single and not in_double:
            break
        out.append(ch)
        i += 1
    return "".join(out).rstrip()


def _parse_scalar(raw: str) -> Any:
    s = raw.strip()
    if s == "" or s in {"null", "Null", "~"}:
        return None if s else ""
    if (s.startswith('"') and s.endswith('"')) or (s.startswith("'") and s.endswith("'")):
        return s[1:-1]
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

    def parse_block(index: int, indent: int) -> tuple[Any, int]:
        if index >= len(rows):
            return {}, index
        if rows[index][1].startswith("- "):
            items: list[Any] = []
            while index < len(rows) and rows[index][0] == indent and rows[index][1].startswith("- "):
                item_text = rows[index][1][2:]
                index += 1
                if item_text.endswith(":") and ": " not in item_text:
                    key = item_text[:-1].strip()
                    child, index = parse_block(index, indent + 2)
                    items.append({key: child})
                elif ": " in item_text or item_text.endswith(":"):
                    mapping: dict[str, Any] = {}
                    key, _, rest = item_text.partition(":")
                    key = key.strip()
                    rest = rest.strip()
                    if rest:
                        mapping[key] = _parse_scalar(rest)
                    else:
                        child, index = parse_block(index, indent + 2)
                        mapping[key] = child
                    while index < len(rows) and rows[index][0] > indent:
                        if rows[index][0] != indent + 2 or rows[index][1].startswith("- "):
                            break
                        nested_key, _, nested_rest = rows[index][1].partition(":")
                        nested_key = nested_key.strip()
                        nested_rest = nested_rest.strip()
                        index += 1
                        if nested_rest:
                            mapping[nested_key] = _parse_scalar(nested_rest)
                        else:
                            child, index = parse_block(index, indent + 4)
                            mapping[nested_key] = child
                    items.append(mapping)
                else:
                    items.append(_parse_scalar(item_text))
            return items, index

        mapping = {}
        while index < len(rows) and rows[index][0] == indent and not rows[index][1].startswith("- "):
            key, _, rest = rows[index][1].partition(":")
            key = key.strip()
            rest = rest.strip()
            index += 1
            if rest:
                mapping[key] = _parse_scalar(rest)
            else:
                child, index = parse_block(index, indent + 2)
                mapping[key] = child
        return mapping, index

    if not rows:
        return {}
    value, _ = parse_block(0, rows[0][0])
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
        pointer = "README.md" in text or text.lower().startswith("see ")
        locator = f"papers/arxiv/{paper_id}/README.md#formalization-notes" if pointer else text
        if len(locator) > MAX_LOCATOR:
            raise AdapterError(f"{paper_id}: divergence locator exceeds {MAX_LOCATOR} characters")
        digest = sha256_hex(readme.read_bytes()) if pointer and readme.exists() else sha256_hex(locator)
        return [{"locator": locator, "sha256": digest}]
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
            digest = item.get("sha256")
            if digest is None:
                digest = sha256_hex(locator)
            if not isinstance(digest, str) or not HASH_RE.fullmatch(digest):
                raise AdapterError(f"{paper_id}: fidelity.divergences[{i}] missing or malformed hash")
            extra = set(item) - {"locator", "sha256"}
            if extra & RAW_TEXT_KEYS or extra:
                raise AdapterError(
                    f"{paper_id}: fidelity.divergences[{i}] has malformed metadata keys {sorted(extra)}"
                )
            out.append({"locator": locator, "sha256": digest})
        if not out:
            raise AdapterError(f"{paper_id}: fidelity.divergences is empty")
        return out
    raise AdapterError(f"{paper_id}: malformed divergence metadata")


def convert_paper(paper_dir: pathlib.Path) -> dict[str, Any]:
    paper_id = paper_dir.name
    yaml_path = paper_dir / "formalization.yaml"
    if not yaml_path.exists():
        raise AdapterError(f"{paper_id}: missing formalization.yaml")
    meta = load_yaml(yaml_path.read_text(encoding="utf-8"))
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
        refs = extract_locators(
            explicit_locator,
            claim_text,
            claim.get("decl_or_module"),
            claim.get("module"),
            claim.get("claim_number") and f"Claim {claim.get('claim_number')}",
        )
        if explicit_locator:
            locator = str(explicit_locator).strip()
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
    for i, claim in enumerate(claims):
        src = claim.get("source") if isinstance(claim, dict) else None
        if not isinstance(claim, dict) or not isinstance(src, dict):
            raise AdapterError(f"{label}: claims[{i}] malformed")
        if not src.get("locator") or not HASH_RE.fullmatch(str(src.get("sha256") or "")):
            raise AdapterError(f"{label}: claims[{i}] missing locator/hash")
        if not HASH_RE.fullmatch(str(claim.get("claim_sha256") or "")):
            raise AdapterError(f"{label}: claims[{i}] missing locator/hash")
    divergences = manifest.get("divergences")
    if not isinstance(divergences, list) or not divergences:
        raise AdapterError(f"{label}: divergences must be a non-empty array")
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


def _normalize_source(text: str) -> str:
    return re.sub(r"\s+", " ", COMMENT_RE.sub("", text)).strip()


def index_lean(paper_dir: pathlib.Path) -> dict[str, dict[str, str]]:
    found: dict[str, dict[str, str]] = {}
    lean_root = paper_dir / "lean"
    if not lean_root.exists():
        return found
    for path in lean_root.rglob("*.lean"):
        text = path.read_text(encoding="utf-8")
        module_name = path.stem
        found[module_name] = {
            "kind": "def",
            "type_text": _normalize_source(text),
            "value_text": "",
            "path": str(path),
        }
        matches = list(DECL_RE.finditer(text))
        for i, match in enumerate(matches):
            kind_word, name = match.group(1), match.group(2)
            start = match.start()
            end = matches[i + 1].start() if i + 1 < len(matches) else len(text)
            body = text[start:end]
            type_text = body
            value_text = ""
            split = re.search(r":=|\bby\b", body)
            if split:
                type_text = body[: split.start()]
                value_text = body[split.start() :]
            record = {
                "kind": KIND_MAP.get(kind_word, "def"),
                "type_text": _normalize_source(type_text),
                "value_text": _normalize_source(value_text),
                "path": str(path),
            }
            found[name] = record
            found[name.split(".")[-1]] = record
    return found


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


def emit_lock(paper_dir: pathlib.Path, manifest: dict[str, Any]) -> dict[str, Any]:
    index = index_lean(paper_dir)
    decls: list[dict[str, Any]] = []
    seen: set[str] = set()
    for claim in manifest["claims"]:
        for name in claim["lean_names"]:
            if name in seen or name.startswith("("):
                continue
            record = index.get(name) or index.get(name.split(".")[-1])
            if record is None:
                continue
            seen.add(name)
            decls.append(hash_declaration(name, record))
    if not decls:
        raise AdapterError(f"{paper_dir.name}: no resolvable Lean names to freeze")
    return {
        "schema_version": LOCK_SCHEMA,
        "hash_algorithm": "sha256",
        "declarations": decls,
    }


def validate_lock(data: Any, path: pathlib.Path) -> dict[str, dict[str, Any]]:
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
    if not isinstance(decls, list) or not decls:
        raise AdapterError(f"{path} declarations must be a non-empty array")
    frozen: dict[str, dict[str, Any]] = {}
    for i, item in enumerate(decls):
        if not isinstance(item, dict):
            raise AdapterError(f"{path} declarations[{i}] must be an object")
        extra_item = set(item) - {
            "name",
            "kind",
            "status",
            "type_sha256",
            "value_sha256",
            "decl_sha256",
        }
        if extra_item:
            raise AdapterError(f"{path} declarations[{i}] has unexpected keys: {sorted(extra_item)}")
        name = item.get("name")
        if not isinstance(name, str) or not name:
            raise AdapterError(f"{path} declarations[{i}] needs a non-empty name")
        if name in frozen:
            raise AdapterError(f"{path} duplicates frozen declaration {name}")
        if item.get("kind") not in KINDS:
            raise AdapterError(f"{path} {name} has invalid kind {item.get('kind')!r}")
        if item.get("status") != "frozen":
            raise AdapterError(f"{path} {name} status must be frozen")
        for field in ("type_sha256", "decl_sha256"):
            if not isinstance(item.get(field), str) or not HASH_RE.fullmatch(item[field]):
                raise AdapterError(f"{path} {name} {field} must be a lowercase SHA-256 hex digest")
        value_hash = item.get("value_sha256")
        if value_hash is not None and (
            not isinstance(value_hash, str) or not HASH_RE.fullmatch(value_hash)
        ):
            raise AdapterError(f"{path} {name} value_sha256 must be a lowercase SHA-256 hex digest")
        frozen[name] = item
    return frozen


def load_rulings(path: pathlib.Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    rulings: list[dict[str, Any]] = []
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        try:
            item = json.loads(line)
        except json.JSONDecodeError as exc:
            raise AdapterError(f"{path}:{lineno}: invalid JSON: {exc}") from exc
        if not isinstance(item, dict):
            raise AdapterError(f"{path}:{lineno}: ruling must be a JSON object")
        extra = set(item) - set(RULING_FIELDS)
        if extra:
            raise AdapterError(f"{path}:{lineno}: unexpected keys {sorted(extra)}")
        missing = [field for field in RULING_FIELDS if field not in item]
        if missing:
            raise AdapterError(f"{path}:{lineno}: missing fields {missing}")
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
    rulings: list[dict[str, Any]], declaration: str, old_hash: str, new_hash: str
) -> dict[str, Any] | None:
    for ruling in rulings:
        if (
            ruling["declaration"] == declaration
            and ruling["old_hash"] == old_hash
            and ruling["new_hash"] == new_hash
        ):
            return ruling
    return None


def current_decl_hash(paper_dirs: list[pathlib.Path], name: str) -> dict[str, Any] | None:
    short = name.split(".")[-1]
    for paper_dir in paper_dirs:
        index = index_lean(paper_dir)
        record = index.get(name) or index.get(short)
        if record is not None:
            return hash_declaration(name, record)
    return None


def check_freeze_lock(
    lock_path: pathlib.Path,
    rulings_path: pathlib.Path,
    paper_dirs: list[pathlib.Path],
) -> None:
    try:
        lock = validate_lock(json.loads(lock_path.read_text(encoding="utf-8")), lock_path)
    except FileNotFoundError as exc:
        raise AdapterError(f"missing file: {lock_path}") from exc
    except json.JSONDecodeError as exc:
        raise AdapterError(f"invalid JSON in {lock_path}: {exc}") from exc
    rulings = load_rulings(rulings_path)
    failures: list[str] = []
    for name, frozen in lock.items():
        current = current_decl_hash(paper_dirs, name)
        old_hash = frozen["decl_sha256"]
        if current is None:
            if matching_ruling(rulings, name, old_hash, REMOVED) is None:
                failures.append(f"frozen declaration removed without ruling: {name}")
            continue
        new_hash = current["decl_sha256"]
        if new_hash != old_hash:
            if matching_ruling(rulings, name, old_hash, new_hash) is None:
                failures.append(
                    f"frozen declaration hash changed without ruling: {name} "
                    f"(old_hash={old_hash} new_hash={new_hash})"
                )
        elif (
            frozen["kind"] != current["kind"]
            or frozen["type_sha256"] != current["type_sha256"]
            or frozen.get("value_sha256") != current.get("value_sha256")
        ):
            failures.append(f"frozen declaration {name} kind/type/value hashes do not match the lock")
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
    for lock_path, rulings_path, papers in discover_locks(root):
        check_freeze_lock(lock_path, rulings_path, papers)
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
        manifests = check_repo_adapter(root) if args.check or not args.emit_lock else convert_repo(root)
        if args.write:
            args.write.mkdir(parents=True, exist_ok=True)
            for manifest in manifests:
                out = args.write / f"{manifest['paper_id']}.manifest.json"
                out.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.emit_lock:
            if not args.paper:
                raise AdapterError("--emit-lock requires --paper")
            paper_dir = root / "papers" / "arxiv" / args.paper
            manifest = convert_paper(paper_dir)
            lock = emit_lock(paper_dir, manifest)
            args.emit_lock.parent.mkdir(parents=True, exist_ok=True)
            args.emit_lock.write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8")
        print(f"antidrift adapter: {len(manifests)} papers, 0 errors")
        return 0
    except AdapterError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        print("antidrift adapter: FAILED")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
