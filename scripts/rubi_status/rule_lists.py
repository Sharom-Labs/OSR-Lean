"""Parse, compare and cache the vendored Rubi rules."""

from __future__ import annotations

import hashlib
import json
import pathlib
import re
import statement_content

from .codes import ROOT

# ------------------------------------------------------------ rule identity

_TOKEN = re.compile(r"\s*([\[\]{},]|[^\[\]{},\s]+)")
_PATTERN_VAR = re.compile(r"([A-Za-z][A-Za-z0-9]*)([_.]+)")
_NAME = re.compile(r"([A-Za-z][A-Za-z0-9]*)([_.]*)")
_COMMUTATIVE = {"Add", "Multiply", "And", "Or", "List"}


def parse_full_form(text: str):
    """Parse the FullForm of data/*.tsv into nested lists [head, args...]."""
    toks = _TOKEN.findall(text)
    pos = 0

    def atom(t):
        if re.fullmatch(r"-?\d+", t):
            return int(t)
        if re.fullmatch(r"-?\d+\.\d*(e-?\d+)?", t):
            return float(t)
        return t

    def expr():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == "{":
            head, close = "List", "}"
        else:
            head = atom(t)
            if pos >= len(toks) or toks[pos] != "[":
                return head
            pos += 1
            close = "]"
        out = [head]
        if toks[pos] == close:
            pos += 1
            return out
        while True:
            out.append(expr())
            t = toks[pos]
            pos += 1
            if t == close:
                return out

    e = expr()
    if pos != len(toks):
        raise ValueError(f"trailing input in {text[:80]!r}")
    return e


def _key(e) -> str:
    return json.dumps(e, separators=(",", ":"))


def _normalize(e, rename=None, erase=False):
    """Read Star as Multiply, flatten Add and Multiply, sort commutative
    arguments, and rename (or erase) pattern-variable names."""
    if isinstance(e, list):
        head = "Multiply" if e[0] == "Star" else e[0]
        args = [_normalize(a, rename, erase) for a in e[1:]]
        if head in ("Add", "Multiply"):
            flat = []
            for a in args:
                flat += a[1:] if isinstance(a, list) and a and a[0] == head else [a]
            args = flat
        if head in _COMMUTATIVE:
            args.sort(key=_key)
        return [head] + args
    if isinstance(e, str) and rename is not None:
        m = _NAME.fullmatch(e)
        if m and m.group(1) in rename:
            return ("V" if erase else rename[m.group(1)]) + m.group(2)
    return e


def canonical_rule(pattern: str, conditions: str, result: str):
    """Two canonical forms of a rule: with its own variable names, and with
    pattern variables renamed v0, v1, ... in order of first appearance."""
    P, C, R = (parse_full_form(t) for t in (pattern, conditions, result))
    names: list[str] = []

    def collect(e):
        if isinstance(e, list):
            for a in e:
                collect(a)
        elif isinstance(e, str) and e != "x_symbol":
            m = _PATTERN_VAR.fullmatch(e)
            if m and m.group(1) not in names:
                names.append(m.group(1))

    collect(P)
    same = {n: n for n in names}
    order: list[str] = []

    def walk(e):
        if isinstance(e, list):
            head = "Multiply" if e[0] == "Star" else e[0]
            args = e[1:]
            if head in ("Add", "Multiply"):
                flat = []
                for a in args:
                    h = a[0] if isinstance(a, list) and a else None
                    flat += a[1:] if h == head or (head == "Multiply" and h == "Star") else [a]
                args = flat
            if head in _COMMUTATIVE:
                args = sorted(args, key=lambda a: (_key(_normalize(a, same, True)), _key(a)))
            for a in args:
                walk(a)
        elif isinstance(e, str) and e != "x_symbol":
            m = _PATTERN_VAR.fullmatch(e)
            if m and m.group(1) not in order:
                order.append(m.group(1))

    walk(P)
    renamed = {n: f"v{i}" for i, n in enumerate(order)}
    return tuple(tuple(_key(_normalize(t, r)) for t in (P, C, R)) for r in (same, renamed))


# Canonical forms of each vendored rule list, with the SHA-256 of the list and of this script
# they were computed from: computing them takes about ten seconds, and the lists rarely change.
RULE_CACHE = ROOT / ".lake" / "status-rules"


def load_rules(tsv: pathlib.Path):
    """Rules of a vendored list: (section path, rule number, Rubi version, canonical forms,
    `statement_content.rule_facts`)."""
    h = hashlib.sha256(tsv.read_bytes())
    for script in (__file__, statement_content.__file__):
        h.update(pathlib.Path(script).read_bytes())
    cache = RULE_CACHE / f"{tsv.stem}.json"
    try:
        stored = json.loads(cache.read_text(encoding="utf-8"))
        if stored["key"] == h.hexdigest():
            return [(p, n, v, tuple(tuple(f) for f in forms), facts) for p, n, v, forms, facts in stored["rules"]]
    except (OSError, ValueError, KeyError, TypeError):
        pass
    out = compute_rules(tsv)
    try:
        RULE_CACHE.mkdir(parents=True, exist_ok=True)
        tmp = cache.with_suffix(".tmp")
        tmp.write_text(json.dumps({"key": h.hexdigest(), "rules": out}), encoding="utf-8")
        tmp.replace(cache)
    except OSError:
        pass
    return out


def compute_rules(tsv: pathlib.Path):
    """`load_rules` without the cache."""
    out = []
    with tsv.open(encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        col = {name: i for i, name in enumerate(header)}
        for line in f:
            c = line.rstrip("\n").split("\t")
            out.append((c[col["section"]], int(c[col["rule"]]), c[col["rubi_version"]],
                        canonical_rule(c[col["pattern"]], c[col["conditions"]], c[col["result"]]),
                        statement_content.rule_facts(*(parse_full_form(c[col[k]])
                                                       for k in ("pattern", "conditions", "result")))))
    return out
