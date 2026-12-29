#!/usr/bin/env python3
"""Look for an instance of every proved Integration rule: a theorem about a rule whose conditions
contradict each other, or exclude every integrand that has a value, says nothing.

    python3 scripts/check_instances.py [EXPORT_DIR] [--full] [--rule ID ...]

For each rule and each domain where the export (default `generated`) has a proof, this draws random
parameter values and repairs them until the conditions hold, by solving a condition for a parameter that
it is linear or quadratic in.  An instance is such values and a point x where the integrand has a value
that is not 0.  Where a rule is proved with fractional powers, powers are read in that way.

A pair of a rule and a domain without an instance fails, unless `data/settled-instances.tsv` has a row
for it, with the argument that a person gave: that it has instances which this search misses, or that it
is meant to be about integrands that are 0.  A rule that has no instance for a reason stays without a proof
(`data/no-instance.tsv`).

What this does not show: a condition or an integrand with a function that this script cannot evaluate
(a head of `rubi1`, an unknown function f(x), a sum) counts as fulfilled, so for those rules only the other
conditions are tested.  The last line says how many pairs that concerns.  The numbers are floating-point
numbers: this finds mistakes in statements, and proves nothing.

A pair whose rule has not changed since it passed is not searched again; `.lake/export-parts/instances.json`
has the hash of what the search reads.  `--full` searches all.  The search has a fixed seed for each pair,
so its result does not depend on the other rules.  OSR_CHECK_JOBS processes run in parallel (default 2).
"""
from __future__ import annotations

import argparse
import cmath
import hashlib
import json
import math
import multiprocessing
import os
import random
import shlex
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SETTLED = ROOT / "data" / "settled-instances.tsv"
STORE = Path(os.environ.get("OSR_EXPORT_STORE") or ROOT / ".lake" / "export-parts") / "instances.json"
KINDS = {"instance", "zero"}

EPS = 1e-9
VALUES = [0.2, 0.6, -0.7, 1, 2, 3, -1, -2, -3, 0.5, -0.5, 1.5, -1.5, 1 / 3, -1 / 3, 2 / 3, 4, 5, -4, 0.25, -0.25, 6,
          -2.5, 2.5, 0, -5, 7]
POINTS = [0.1, 0.3, 0.7, 1.3, 2.2, 3.7, -0.2, -0.6, -1.4, -3.1, 10.3, -11.7]
STEPS = 25
# Numbers of random starts: most pairs need one, and the rounds with more are for the few that are left.
ROUNDS = (40, 250, 1000)


class NoValue(Exception):
    """The term has no value here."""


class Unknown(Exception):
    """This script cannot evaluate the term."""


NUMERIC = (NoValue, OverflowError, ZeroDivisionError, ValueError)


def op(e: dict) -> str:
    f = e.get("applicant") or {}
    return f"{f.get('cd')}#{f.get('name')}" if f.get("kind") == "OMS" else ""


def is_int(z: complex) -> bool:
    return abs(z.imag) < EPS and abs(z.real - round(z.real)) < EPS


def closed(e: dict) -> bool:
    return e.get("kind") not in ("OMV", "OMBIND") and all(map(closed, e.get("arguments", [])))


def off_cut(z: complex) -> bool:
    return z.real > EPS or abs(z.imag) > EPS


def inside(z: complex, real: bool) -> bool:
    return abs(z.real) < 1 - EPS or (not real and abs(z.imag) > EPS)


FUNCTIONS = {
    "sin": cmath.sin, "cos": cmath.cos, "tan": cmath.tan, "exp": cmath.exp, "sinh": cmath.sinh, "cosh": cmath.cosh,
    "tanh": cmath.tanh, "sec": lambda z: 1 / cmath.cos(z), "csc": lambda z: 1 / cmath.sin(z),
    "cot": lambda z: cmath.cos(z) / cmath.sin(z), "sech": lambda z: 1 / cmath.cosh(z),
    "csch": lambda z: 1 / cmath.sinh(z), "coth": lambda z: 1 / cmath.tanh(z)}
# with the points where they are used; a point on a branch cut is not
INVERSE = {
    "arctan": (cmath.atan, lambda z, real: inside(z * -1j, False) or abs(z) < EPS),
    "arcsinh": (cmath.asinh, lambda z, real: inside(z * -1j, False) or abs(z) < EPS),
    "arcsin": (cmath.asin, inside), "arccos": (cmath.acos, inside), "arctanh": (cmath.atanh, inside),
    "arccosh": (cmath.acosh, lambda z, real: z.real > 1 + EPS or (not real and abs(z.imag) > EPS))}


def value(e: dict, env: dict, real: bool, fractional: bool) -> complex:
    kind = e.get("kind")
    if kind == "OMI":
        return complex(int(e["integer"]))
    if kind == "OMV" and e["name"] in env:
        return env[e["name"]]
    if kind == "OMS" and e["name"] == "pi":
        return complex(math.pi)
    if kind == "OMS" and e["name"] == "i":
        if real:
            raise NoValue
        return 1j
    f = op(e) if kind == "OMA" else ""
    cd, _, name = f.partition("#")
    if not f or cd in ("rubi1", "osr1", "calculus1") or name == "sum":
        raise Unknown
    a = [value(x, env, real, fractional) for x in e["arguments"]]
    if name == "plus":
        return sum(a)
    if name == "times":
        return math.prod(a)
    if name == "minus":
        return a[0] - a[1]
    if name == "unary_minus":
        return -a[0]
    if name == "divide":
        if abs(a[1]) < EPS:
            raise NoValue
        return a[0] / a[1]
    if name == "power":
        base, p = a
        if is_int(p):
            k = round(p.real)
            if abs(base) < EPS and (k < 0 or (fractional and not closed(e["arguments"][1]))):
                raise NoValue
            if abs(k) > 60:
                raise NoValue
            return base ** k
        if not fractional or (base.real <= EPS if real else not off_cut(base)):
            raise NoValue
        return cmath.exp(p * cmath.log(base))
    if name == "root":
        base, n = a
        if abs(n - 2) > EPS or (base.real < -EPS if real else abs(base) > EPS and not off_cut(base)):
            raise NoValue
        return cmath.sqrt(base)
    if name == "ln":
        if a[0].real <= EPS if real else not off_cut(a[0]):
            raise NoValue
        return cmath.log(a[0])
    if name == "abs":
        return complex(abs(a[0]))
    if name in FUNCTIONS:
        return FUNCTIONS[name](a[0])
    if name in INVERSE:
        g, defined = INVERSE[name]
        if not defined(a[0], real):
            raise NoValue
        return g(a[0])
    raise Unknown


def holds(c: dict, env: dict, real: bool, fractional: bool) -> bool:
    f = op(c) if c.get("kind") == "OMA" else ""
    name, a = f.partition("#")[2], c.get("arguments", [])
    if f == "osr1#off_cut_complex" and not real and a[0]["variables"][0]["name"] not in names(a[0]["object"], set()):
        z = value(a[0]["object"], env, real, fractional)  # a condition that a constant is off the cut
        return abs(z.imag) > EPS or z.real > EPS
    if f.startswith(("osr1#away", "osr1#off")):  # says at which points the rule claims nothing
        return True
    if name == "or":
        unknown = False
        for d in a:
            try:
                if holds(d, env, real, fractional):
                    return True
            except Unknown:
                unknown = True
            except NUMERIC:
                pass
        if unknown:
            raise Unknown
        return False
    if name == "and":
        return all([holds(d, env, real, fractional) for d in a])
    if name == "defined":
        value(a[0], env, real, fractional)
        return True
    if name in ("in", "notin"):
        z = value(a[0], env, real, fractional)
        if a[1].get("name") == "Z":
            return is_int(z) == (name == "in")
        raise Unknown  # a floating-point number does not say whether it is a fraction
    if name in ("eq", "neq", "gt", "geq"):
        u, v = (value(x, env, real, fractional) for x in a)
        if name in ("eq", "neq"):
            return (abs(u - v) < 1e-7) == (name == "eq")
        if abs(u.imag) > EPS or abs(v.imag) > EPS:
            return False
        return u.real > v.real + EPS if name == "gt" else u.real >= v.real - EPS
    raise Unknown


def names(e, out: set) -> set:
    if isinstance(e, list):
        for x in e:
            names(x, out)
    elif isinstance(e, dict):
        if e.get("kind") == "OMV":
            out.add(e["name"])
        for x in e.values():
            if isinstance(x, (list, dict)):
                names(x, out)
    return out


def draw(rng: random.Random, real: bool) -> complex:
    z = complex(rng.choice(VALUES))
    if not real and rng.random() < 0.15:
        z = z * 1j if rng.random() < 0.6 else z + 1j
    return z


def repair(c: dict, env: dict, real: bool, fractional: bool, rng: random.Random) -> None:
    """Change one parameter so that the condition may hold: solve for it if the condition is linear or quadratic in it."""
    name, a = op(c).partition("#")[2], c.get("arguments", [])
    if name in ("or", "and"):
        return repair(rng.choice(a), env, real, fractional, rng)
    variables = sorted(names(c, set()) & env.keys())
    if not variables:
        return None
    v = rng.choice(variables)
    new = draw(rng, real)
    if name in ("eq", "gt", "geq", "in"):
        def f(z: complex) -> complex:
            at = {**env, v: z}
            u = value(a[0], at, real, fractional)
            return u if name == "in" else u - value(a[1], at, real, fractional)
        target = {"eq": 0, "gt": rng.choice([0.5, 1, 2, 3]), "geq": rng.choice([0, 1, 2])}.get(
            name, rng.choice([-3, -2, -1, 1, 2, 3, 0]))
        try:
            y1, y2, y3 = f(1 + 0j), f(2 + 0j), f(3 + 0j)
            q = (y3 - 2 * y2 + y1) / 2
            z = None
            if abs(q) > 1e-7 and name != "in":
                m = y2 - y1 - 3 * q
                root = cmath.sqrt(m * m - 4 * q * (y1 - m - q - target))
                z = (-m + rng.choice([1, -1]) * root) / (2 * q)
            elif abs(y2 - y1) > EPS:
                z = 1 + (target - y1) / (y2 - y1)
            if z is not None and not (real and abs(z.imag) > 1e-6):
                new = complex(z.real) if real else z
        except (*NUMERIC, Unknown):
            pass
    env[v] = new
    return None


def search(rule: dict, real: bool, fractional: bool, tries: int, rng: random.Random) -> str | None:
    """"found", or "partly" if something was not evaluated, or None if there is no instance among the samples."""
    binder = rule["pattern"]["arguments"][0]
    x, integrand, conditions = binder["variables"][0]["name"], binder["object"], rule["conditions"]
    parameters = sorted(names(conditions, names(integrand, set())) - {x})
    for _ in range(tries):
        env = {v: draw(rng, real) for v in parameters}
        for _ in range(STEPS):
            bad, unknown = [], False
            for c in conditions:
                try:
                    if not holds(c, env, real, fractional):
                        bad.append(c)
                except Unknown:
                    unknown = True
                except NUMERIC:
                    bad.append(c)
            if not bad:
                break
            repair(rng.choice(bad), env, real, fractional, rng)
        else:
            continue
        for x0 in POINTS:
            env[x] = complex(x0) if real else complex(x0, 0.37)
            try:
                if abs(value(integrand, env, real, fractional)) > 1e-12:
                    return "partly" if unknown else "found"
            except Unknown:
                return "partly"
            except NUMERIC:
                pass
    return None


def job(task: tuple) -> tuple:
    rule, domain, fractional = task
    rng = random.Random(f"{rule['id']} {domain}")
    for tries in ROUNDS:
        if result := search(rule, domain == "real", fractional, tries, rng):
            return rule["id"], domain, result
    return rule["id"], domain, None


def proved(out: Path) -> list[tuple[dict, str, bool]]:
    """The rules with each domain where they are proved, and whether with fractional powers."""
    rules = json.loads((out / "integration.osr.json").read_text(encoding="utf-8"))["rules"]
    records = json.loads((out / "integration.fractional_powers.json").read_text(encoding="utf-8"))["records"]

    def domains(r: dict) -> set:
        return {v["domain"] for v in r["verification"] if v["status"] == "proved"}
    with_powers = {r["id"]: domains(r) for r in records}
    return [(r, d, d in with_powers.get(r["id"], ())) for r in rules
            for d in ("complex", "real") if d in domains(r) | with_powers.get(r["id"], set())]


def settled() -> dict[tuple[str, str], str]:
    rows = {}
    for n, line in enumerate(SETTLED.read_text(encoding="utf-8").splitlines(), 1):
        if line and not line.startswith("#"):
            cells = line.split("\t")
            if len(cells) != 4 or cells[1] not in ("real", "complex") or cells[2] not in KINDS or not cells[3].strip():
                raise SystemExit(f"{SETTLED.relative_to(ROOT)}:{n}: want rule, domain, {' or '.join(sorted(KINDS))}, reason")
            if (key := (cells[0], cells[1])) in rows:
                raise SystemExit(f"{SETTLED.relative_to(ROOT)}:{n}: a second row for {cells[0]} ({cells[1]})")
            rows[key] = cells[2]
    return rows


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("export", nargs="?", default="generated")
    p.add_argument("--full", action="store_true", help="also search the pairs that passed before")
    p.add_argument("--rule", action="append", help="only this rule")
    a = p.parse_args(argv)
    start = time.monotonic()
    export_dir = ROOT / a.export
    try:
        pairs = proved(export_dir)
    except (OSError, ValueError, KeyError) as exc:
        rule = f" for {', '.join(a.rule)}" if a.rule else ""
        p.exit(2, f"check-instances{rule}: cannot read export in {export_dir}: {exc}\n"
                  f"Run `just export {shlex.quote(a.export)}`, then rerun check-instances.\n")
    if a.rule and (unknown := sorted(set(a.rule) - {r["id"] for r, _, _ in pairs})):
        p.exit(2, f"check-instances: no proved export record for {', '.join(unknown)} in {export_dir}.\n"
                  "Run `just verify-changed origin/main`, then check the rule id and its verification status.\n")
    rows = settled()
    old = sorted(rows.keys() - {(r["id"], d) for r, d, _ in pairs})
    for rule, domain in old:
        print(f"{rule} ({domain}) has a row in {SETTLED.relative_to(ROOT)}, but no proof there: remove the row")

    tool = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    try:
        stored = json.loads(STORE.read_text(encoding="utf-8"))
        known = stored["pairs"] if stored["tool"] == tool else {}
    except (OSError, ValueError, KeyError, TypeError):
        known = {}
    result, tasks, keys = {}, [], {}
    for r, d, f in pairs:
        if (r["id"], d) in rows or (a.rule and r["id"] not in a.rule):
            continue
        key = hashlib.sha256(json.dumps([r["id"], r["pattern"], r["conditions"], d, f], sort_keys=True).encode()).hexdigest()
        keys[r["id"], d] = key
        if key in known and not a.full and not a.rule:
            result[r["id"], d] = known[key]
        else:
            tasks.append(({k: r[k] for k in ("id", "pattern", "conditions")}, d, f))
    jobs = max(1, int(os.environ.get("OSR_CHECK_JOBS", "2")))
    if len(tasks) < 200 or jobs == 1:
        new = list(map(job, tasks))
    else:
        with multiprocessing.Pool(jobs) as pool:
            new = pool.map(job, tasks, chunksize=50)
    result |= {(rule, d): found for rule, d, found in new}
    missing = sorted(k for k, found in result.items() if found is None)
    for rule, domain in missing:
        print(f"{rule} is proved over {domain}, but no instance was found: its conditions may contradict each other, or its "
              "integrand may be 0 or without a value wherever they hold")
    if missing:
        print(f"Check the conditions first. If they are right and the search misses a witness, "
              f"record the argument in {SETTLED.relative_to(ROOT)}.")
        print(f"After any fix, run `just verify-changed origin/main` to refresh the export and retry.")
    if not a.rule:
        STORE.parent.mkdir(parents=True, exist_ok=True)
        tmp = STORE.with_suffix(".tmp")
        tmp.write_text(json.dumps({"tool": tool, "pairs": {keys[k]: v for k, v in result.items() if v}}))
        tmp.replace(STORE)
    partly = sum(v == "partly" for v in result.values())
    print(f"instances: {len(tasks)} of {len(pairs)} pairs of a rule and a domain searched, {len(rows)} settled by hand, "
          f"{len(missing)} without an instance; in {partly} something was not evaluated ({time.monotonic() - start:.0f} s)")
    return 1 if missing or old else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
