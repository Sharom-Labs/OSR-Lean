"""Group declarations by rule and choose where a proof file can be cut."""

from __future__ import annotations

import json
import re
from collections import Counter, defaultdict

from .source import KINDS, LIBRARY, RULE, File, key, rule_names

def seconds(module: str, file: File) -> dict[int, float]:
    """For each declaration, the time of the steps over half a second in Lake's log."""
    out: dict[int, float] = defaultdict(float)
    try:
        log = json.loads((LIBRARY / (module.replace(".", "/") + ".trace")).read_text())["log"]
    except (OSError, ValueError, KeyError):
        return out
    lines = [(x.line, i) for i, x in enumerate(file.items)]
    for message in log:
        text = message["message"]
        if m := re.match(r"\S+\.lean:(\d+):\d+: ", text):
            owner = max((i for n, i in lines if n <= int(m[1])), default=None)
            out[owner] += sum(float(v) * (0.001 if u == "ms" else 1) for v, u in re.findall(r"took ([\d.]+)(ms|s)\b", text))
    return out


# --------------------------------------------------------------------------------------------------------- the parts

def groups(file: File, use: dict[int, set[int]], rows: set[tuple[int, int]]) -> tuple[dict, dict[int, set]]:
    """(rule -> places of its declarations, helper -> the rules that use it).  A helper of one rule is in its group."""
    of: dict[tuple[int, int], set[int]] = {k: set() for k in rows}
    helpers = []
    for i in file.declarations:
        if (k := key(file.items[i].name)) is not None:
            of.setdefault(k, set()).add(i)
        else:
            helpers.append(i)
    users: dict[int, set] = {h: set() for h in helpers}
    changed = True
    while changed:
        changed = False
        for i, used in use.items():
            mine = {key(file.items[i].name)} if i not in users else users[i]
            for h in used & users.keys():
                if not mine <= users[h]:
                    users[h] |= mine
                    changed = True
    shared = {}
    for h, rules in users.items():
        if not rules:   # used by nothing here: with the declaration that follows
            near = [key(file.items[i].name) for i in file.declarations if i > h and i not in users] or \
                   [key(file.items[i].name) for i in reversed(file.declarations) if i < h and i not in users]
            rules = {near[0]}
        if len(rules) == 1:
            of[next(iter(rules))].add(h)
        else:
            shared[h] = rules
    return of, shared


def cut(keys: list, weight: dict, links: dict[int, set], family: dict) -> list[list]:
    """The rules in parts: near weight 1, few cuts between rules that share something, and few families in one part."""
    n, best = len(keys), {0: (0.0, 0)}
    place = {k: i for i, k in enumerate(keys)}
    spans = [(min(place[k] for k in ks), max(place[k] for k in ks)) for ks in links.values()]
    for b in range(1, n + 1):
        options = []
        for a in range(b):
            w = sum(weight[k] for k in keys[a:b])
            heavy = sum(weight[k] > 0.05 for k in keys[a:b])
            if w > 1.1 and heavy > 1:
                continue
            across = sum(lo < a <= hi for lo, hi in spans)
            mixed = sum(family[x] != family[y] for x, y in zip(keys[a:b], keys[a + 1:b]))
            options.append((best[a][0] + (w ** 2 if w <= 1 else 1 + 4 * (w - 1)) + 0.8 + 0.3 * across + 0.25 * min(mixed, 3), a))
        best[b] = min(options)
    out, b = [], n
    while b:
        a = best[b][1]
        out.insert(0, keys[a:b])
        b = a
    return out


ACTIONS = {"ClosedForm": "InClosedForm", "Reduction": "ByReduction", "Expansion": "ByExpansion", "Rewriting": "ByRewriting",
           "Substitution": "BySubstitution", "ByParts": "ByParts", "Unevaluated": "InUnevaluated"}
TITLE = re.compile(rf"(.+?)({'|'.join(ACTIONS)})(?![a-z])(.*)")


def ranges(keys: list) -> str:
    """`Rules001To051AndVersion4_16Rules002To023`."""
    out = []
    for k, kind in enumerate(KINDS):
        if numbers := [n for g, n in keys if g == k]:
            a, b = min(numbers), max(numbers)
            out.append(f"{kind}Rule{a:03}" if a == b else f"{kind}Rules{a:03}To{b:03}")
    return "And".join(out)


def kinds_of(title: str) -> list[str]:
    """The kinds of the factors in the name of a rule, without their exponents: `TwoLinearPowersOverSqrtQuadratic...` has
    `Linear` and `Quadratic`."""
    title = m[1] if (m := TITLE.fullmatch(title)) else title
    out = []
    for f in re.split(r"Times(?=[A-Z])|Over(?=[A-Z])|(?<=[a-z])And(?=[A-Z])", title.replace("ProductOf", "")):
        before = None
        while f != before:
            before = f
            f = re.sub(r"^(?:Two|Three|Four|Five|One(?=$)|Sqrts?(?:Of)?|(?:Cube|Fourth|Sixth|Eighth)Roots?Of|"
                       r"(?:Fractional|ThreeHalves|FiveHalves|HalfInteger)?Powers?Of|SquareOf|CubeOf|Unary)(?=[A-Z]|$)", "", f)
            f = re.sub(r"(?:Powers?|Squared|Cubed|To[A-Z][a-z]+(?:Halves|Thirds|Fourths|Fifths|Sixths|Half|Third|Fourth))$", "", f)
        f = re.sub(r"^(X|Linear|Binomial|Trinomial|Quadratic|QuadraticBinomial|Polynomial)s$", r"\1", f)
        if f and f not in out:
            out.append(f)
    return out


FUNCTION = re.compile(r"(?:Arc(?:sin|cos|tan|cot|sec|csc)|Sin|Cos|Tan|Cot|Sec|Csc)h?(?![a-z])")


def loosely(titles: list[str]) -> str:
    """What the rules have in common if exponents, and pairs such as sine and cosine, don't count."""
    kinds = [kinds_of(x) for x in titles]
    for simpler in (lambda k: k, lambda k: FUNCTION.sub("@", k), lambda k: FUNCTION.sub("@", k.replace("Binomial", "") if k.startswith("Quadratic") else k)):
        same = [k for k in dict.fromkeys(map(simpler, kinds[0])) if all(k in map(simpler, ks) for ks in kinds)]
        if not same:
            continue
        found = []
        for k in same:
            if "@" in k:
                functions = list(dict.fromkeys(x for ks in kinds for y in ks if simpler(y) == k for x in FUNCTION.findall(y)))
                if len(functions) > 3:
                    return ""
                k = k.replace("@", "Or".join(functions), 1).replace("@", "Or".join(functions))
            found.append(k)
        return "WithPowersOf" + "And".join(found) if any("Power" in x or "Sqrt" in x or "Root" in x for x in titles) else "With" + "And".join(found)
    return ""


def described(names: list[str]) -> str:
    """What the rules have in common, as the names of the files say it: `OfLinearPowerByReduction`."""
    titles = {re.sub(r"(?:Nondegenerate|ListCopy)+$", "", RULE.sub("", n, count=1)) for n in names}
    found = [m for t in titles if (m := TITLE.fullmatch(t))]
    if not found or len(found) < len(titles):
        return loosely(sorted(titles))
    factors = [[f for f in re.split(r"Times(?=[A-Z])|Over(?=[A-Z])", m[1]) if f != "One"] for m in found]
    same = [] if any("ProductOf" in m[1] for m in found) else \
        [f for f in dict.fromkeys(factors[0]) if all(f in x for x in factors)]
    actions = {m[2] for m in found}
    if not same:
        return loosely(sorted(titles)) + (ACTIONS[actions.pop()] if len(actions) == 1 else "")
    return ("Of" + "And".join(same) if same else "") + (ACTIONS[actions.pop()] if len(actions) == 1 else "")


def base_names(names: set[str]) -> list[str]:
    """The rules without their variants."""
    return sorted(n for n in names if not rule_names.variant_of(n, names))
