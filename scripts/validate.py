# /// script
# requires-python = ">=3.11"
# dependencies = ["jsonschema-rs>=0.26"]
# ///
"""Validate exported rule sets against the interchange schema (`just validate`).

    uv run --script scripts/validate.py [--full] SCHEMA FILE...

Also checks that every OpenMath symbol a rule uses is in the file's symbol table, without which a
reader must reject the file.

And that the number of upper parameters in front of the arguments of `rubi1#HypergeometricPFQ` is a
literal that fits them (OSR/Heads/HypergeometricPFQ.lean).

Sections that were valid before are not checked again: the export writes next to `integration.osr.json` where each
section's rules are in it (`integration.sections.tsv`), and `.lake/export-parts/validated.json` has the hash of the text
of every section that passed, for this schema and this script (see `sections_ok`).  This only ever saves
work on a valid file: if a section is new it is checked, and if anything is wrong with a section, with the
file around the sections, or with the symbol table, the whole file is checked and that result counts.
`--full` checks everything.

Uses jsonschema-rs, a Rust validator (seconds where check-jsonschema took minutes), with format
checking.  Prints the first errors of each invalid file and exits 1 if any file is invalid or
is not JSON.
"""
import hashlib
import json
import os
import re
import sys
import time
from importlib.metadata import version
from pathlib import Path

import jsonschema_rs


def missing_symbols(doc: dict) -> dict[str, str]:
    """The symbols a rule uses that the symbol table lacks, each with one rule that uses it."""
    table = {(s["cd"], s["name"]) for s in doc.get("symbols", [])}
    missing: dict[str, str] = {}
    for rule in doc.get("rules", []):
        stack = [rule["pattern"], rule["replacement"], rule["conditions"]]
        while stack:
            x = stack.pop()
            if isinstance(x, list):
                stack.extend(x)
            elif isinstance(x, dict):
                if x.get("kind") == "OMS" and (x["cd"], x["name"]) not in table:
                    missing.setdefault(f"{x['cd']}#{x['name']}", rule["id"])
                stack.extend(x.values())
    return missing


def bad_pfq(doc: dict) -> list[str]:
    """The rules with a `rubi1#HypergeometricPFQ` whose first argument is not a literal `p` with
    `2 p + 1` or more arguments behind it: `p` upper parameters, at least as many lower, and `z`.  The
    one other form with a meaning is ₃F₂: `p = 3` and 6 arguments."""
    bad = []
    for rule in doc.get("rules", []):
        stack = [rule["pattern"], rule["replacement"], rule["conditions"]]
        while stack:
            x = stack.pop()
            if isinstance(x, list):
                stack.extend(x)
            elif isinstance(x, dict):
                f = x.get("applicant")
                if isinstance(f, dict) and (f.get("cd"), f.get("name")) == ("rubi1", "HypergeometricPFQ"):
                    p, *rest = x.get("arguments") or [{}]
                    n = p.get("integer") if p.get("kind") == "OMI" else None
                    if type(n) is not int or n < 0 or (2 * n + 1 > len(rest) and (n, len(rest)) != (3, 6)):
                        bad.append(rule["id"])
                stack.extend(x.values())
    return sorted(set(bad))


def symbol(x) -> tuple | None:
    return (x.get("cd"), x.get("name")) if isinstance(x, dict) and x.get("kind") == "OMS" else None


def bad_operators(doc: dict) -> list[str]:
    """The rules with an `arith1#sum` or a `calculus1#diff` that does not have the form of the content
    dictionaries: `sum(integer_interval(a, b), λk. u)`, and `diff(λx. u)` with this one argument."""
    bad = set()
    for rule in doc.get("rules", []):
        stack = [rule["pattern"], rule["replacement"], rule["conditions"]]
        while stack:
            x = stack.pop()
            if isinstance(x, list):
                stack.extend(x)
            elif isinstance(x, dict):
                f, args = symbol(x.get("applicant")), x.get("arguments") or []
                kinds = [a.get("kind") for a in args]
                if f == ("arith1", "sum") and not (
                        len(args) == 2 and kinds[1] == "OMBIND" and len(args[0].get("arguments") or []) == 2
                        and symbol(args[0].get("applicant")) == ("interval1", "integer_interval")):
                    bad.add(rule["id"])
                if f == ("calculus1", "diff") and kinds != ["OMBIND"]:
                    bad.add(rule["id"])
                stack.extend(x.values())
    return sorted(bad)


VALIDATED = Path(os.environ.get("OSR_EXPORT_STORE")
                 or Path(__file__).resolve().parent.parent / ".lake" / "export-parts") / "validated.json"


def symbols_of(rules: list) -> list[str]:
    return sorted(missing_symbols({"symbols": [], "rules": rules}))


def sections_ok(path: Path, schema: bytes, validator) -> str | None:
    """Whether the file is valid, using what is known about its sections: a text for the user, or None if the whole file
    has to be checked.

    The file is `head`, the texts of the sections with commas between them, and `tail`.  It is the JSON document of
    head and tail with the sections' rules as its `rules` if (1) head and tail with one string between them are a JSON
    document whose `rules` are this string, and (2) each section's text between brackets is a JSON array.  The schema asks
    nothing of `rules` except that every element is a rule, so the file is valid if (3) the document without rules is
    valid, and (4) every rule is.  (2) and (4) are what is remembered of a section, by its text; the source digest
    in it, which changes with every commit, must be that of the document, which (3) checks, and is left out."""
    table = path.with_name(path.name.replace(".osr.json", ".sections.tsv"))
    if table == path or not table.exists():
        return None
    data = path.read_bytes()
    spans = [(int(a), int(a) + int(n)) for _, a, n in
             (line.split("\t") for line in table.read_text(encoding="utf-8").splitlines()[1:])]
    if not spans or json.loads(schema)["properties"]["rules"] != {"type": "array", "items": {"$ref": "#/$defs/rule"}}:
        return None
    for (_, end), (start, _) in zip(spans, spans[1:]):
        if data[end:start].strip() != b"," or end > start:
            return None
    mark = "the place of the rules"
    shell = json.loads(data[:spans[0][0]] + json.dumps(mark).encode() + data[spans[-1][1]:])
    if shell["rules"] != [mark]:
        return None
    shell["rules"] = []
    digest = shell["build"]["source_digest"]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", digest) or not validator.is_valid(shell):
        return None
    tool = hashlib.sha256(schema + Path(__file__).read_bytes() + version("jsonschema-rs").encode()).hexdigest()
    try:
        known = json.loads(VALIDATED.read_text())
        known = known["sections"] if known["tool"] == tool else {}
    except (OSError, ValueError, KeyError, TypeError):
        known = {}
    value = f'"{digest}"'.encode()
    now, new = {}, []
    for start, end in spans:
        text = data[start:end]
        key = hashlib.sha256(text.replace(value, b'""')).hexdigest()
        if key in known:
            now[key] = known[key]
        else:
            rules = json.loads(b"[" + text + b"]")
            new += rules
            now[key] = symbols_of(rules)
    doc = {**shell, "rules": new}
    if not validator.is_valid(doc) or bad_pfq(doc) or bad_operators(doc):
        return None
    listed = {f"{s['cd']}#{s['name']}" for s in shell["symbols"]}
    if any(s not in listed for used in now.values() for s in used):
        return None
    if now != known:
        VALIDATED.parent.mkdir(parents=True, exist_ok=True)
        tmp = VALIDATED.with_suffix(".tmp")
        tmp.write_text(json.dumps({"tool": tool, "sections": now}))
        tmp.replace(VALIDATED)
    return f"{len(new)} rules checked, the other sections were valid before"


def main(argv: list[str]) -> int:
    full = "--full" in argv
    argv = [a for a in argv if a != "--full"]
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    schema_path, *files = argv
    schema = Path(schema_path).read_bytes()
    validator = jsonschema_rs.validator_for(json.loads(schema), validate_formats=True)
    bad = 0
    for path in files:
        start = time.monotonic()
        try:
            known = None if full else sections_ok(Path(path), schema, validator)
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            known = None
        if known:
            print(f"{path}: ok ({known}; {time.monotonic() - start:.2f} s)")
            continue
        try:
            with open(path, encoding="utf-8") as f:
                doc = json.load(f)
        except (OSError, ValueError) as e:
            print(f"{path}: INVALID (cannot read JSON: {e})")
            bad += 1
            continue
        errors = list(validator.iter_errors(doc))
        for e in errors[:5]:
            where = "/".join(str(k) for k in e.instance_path) or "(root)"
            print(f"{path}: at {where}: {e.message}")
        if len(errors) > 5:
            print(f"{path}: ... and {len(errors) - 5} more errors")
        missing = {} if errors else missing_symbols(doc)
        for s, rule in sorted(missing.items()):
            print(f"{path}: {s}, used by {rule}, is not in the symbol table")
        pfq = [] if errors else bad_pfq(doc)
        for rule in pfq:
            print(f"{path}: {rule}: the parameter count of rubi1#HypergeometricPFQ is not a literal in range")
        operators = [] if errors else bad_operators(doc)
        for rule in operators:
            print(f"{path}: {rule}: arith1#sum or calculus1#diff does not have the form of its content dictionary")
        failed = bool(errors or missing or pfq or operators)
        bad += failed
        print(f"{path}: {'INVALID' if failed else 'ok'} ({time.monotonic() - start:.2f} s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
