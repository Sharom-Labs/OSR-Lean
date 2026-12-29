"""Construct replayable parameters from the written conditions, then look for an open chart."""
from dataclasses import dataclass
import random

import mpmath as mp

from range_conditions import holds, inst, polynomial
from range_sampling import Sample, symbols, walk
from range_statements import Unsupported
from range_values import Function, NoValue, fraction, near, variables


@dataclass(frozen=True)
class Projection:
    condition: tuple
    parameter: str
    route: int
    offset: int


def controls(conditions, params):
    """List alternatives, not extra conjuncts. Each repaired assignment is checked again."""
    return [(tuple(c), sorted(variables(c) & set(params)))
            for cond in conditions for c in walk(cond)
            if c[0] in ('eq', 'ne', 'int', 'nint', 'gt', 'ge')]


def difference(c):
    return c[1] if len(c) == 2 else ('app2', 'sub', c[1], c[2])


def project(proj, env, fs, real):
    """Solve an affine or quadratic slice; choose a signed offset for inequalities."""
    c, param = proj.condition, proj.parameter
    expr = inst(difference(c), fs)
    p = polynomial(expr, param, env, real)
    if p is None or not 2 <= len(p) <= 3:
        return False
    if any(not mp.isfinite(z) for z in p) or near(p[-1]):
        return False
    t = mp.mpf(proj.offset) / 2
    if c[0] in ('int', 'nint'):
        p = [p[0] - t, *p[1:]]
    if len(p) == 2:
        a, b = p
        y = -a / b
    else:
        a, b, g = p
        rad = b*b - 4*a*g
        if real and rad < 0:
            return False
        y = (-b + (-1 if proj.route else 1)*mp.sqrt(rad)) / (2*g)
    if c[0] in ('gt', 'ge', 'ne') and len(p) == 2:
        y += t / b
    elif c[0] in ('gt', 'ge', 'ne'):
        y += t
    trial = env | {param: mp.re(y) if real else y}
    if not holds(c, trial, real, fs):
        return False
    env[param] = trial[param]
    return True


def concrete(x):
    v = ('var', x)
    sq = lambda w: ('pow', w, ('int', 2))
    add = lambda a, b: ('app2', 'add', a, b)
    return (v, add(sq(v), ('int', 1)), ('app1', 'sin', v), ('app1', 'exp', v),
            add(sq(('app2', 'sub', v, ('int', 1))), ('int', 2)))


def seeds(d, real, n):
    """Yield base assignments and repair recipes; replay recipes at higher precision."""
    params, names = symbols(d)
    arities = {e[1]: len(e[2]) for e in walk([d['body'], d['result'], d['conditions'],
                                              [b for _, b in d['integrals']]]) if e[0] == 'fn'}
    x = d['x']
    forced = set(d.get('independent', ()))
    leaves = controls(d['conditions'], params)
    constructive = [c for c in leaves if c[1]]
    power_parameters = {p for e in walk(d['body']) if e[0] == 'pow' for p in variables(e[2])}
    all_points = ('1/2', '1', '-1/2', '1/8', '2', '-2', '1/32', '4/5', '-6/5', '5/2', '1/100', '7/2')
    if not real:
        all_points += (['0.3', '0.2'], ['-0.4', '0.7'], ['1.1', '-0.6'], ['2.5', '0.1'])
    rng = random.Random(74283)
    for i in range(n):
        v = concrete(x)[i % 5]
        fs = {f: (Function(x, v) if arities.get(f) == 1 and f not in forced and i % 8 != 0 else 1)
              for f in names}
        pool = ('1', '2', '1/2', '-1', '3/2', '3', '-2', '0', '-1/2', '1/4')
        params0 = {p: ('1' if i < 2 else rng.choice(pool) if i % 5 else pool[i % len(pool)]) for p in params}
        if not real and i % 4 == 1:
            for p in params:
                if p not in power_parameters and rng.randrange(3) == 0:
                    params0[p] = [str(rng.choice((-2, -1, 1, 2))), str(rng.choice((-1, 1)))]
        order = list(constructive)
        if i % 3:
            rng.shuffle(order)
        recipes = []
        for c, names0 in order:
            names0 = sorted(names0, key=lambda p: p in power_parameters)
            # Try a different variable on each repeat. Prefer affine coefficient
            # variables over exponent parameters (the latter may be nonlinear).
            start = (i // 5) % len(names0)
            names0 = names0[start:] + names0[:start]
            delta = {'gt': 2, 'ge': 0, 'ne': 1, 'int': (-2, 0, 2, 4, 6)[i % 5],
                     'nint': (-3, -1, 1, 3)[i % 4]}.get(c[0], 0)
            recipes.append(tuple(Projection(c, p, i % 2, delta) for p in names0))
        holes = {h: '0' for h, _ in d['integrals']}
        start = i % len(all_points)
        yield Sample(params0, fs, all_points[start], holes), recipes, all_points[start:] + all_points[:start]


def assignment(d, seed, recipes, real):
    env, _ = seed.at_precision(d, real)
    for _ in range(3):
        changed = False
        for options in recipes:
            try:
                if holds(options[0].condition, env, real, seed.functions):
                    continue
            except (NoValue, Unsupported, ValueError, ZeroDivisionError):
                pass
            for proj in options:
                try:
                    if project(proj, env, seed.functions, real):
                        changed = True
                        break
                except (NoValue, Unsupported, ValueError, TypeError, ZeroDivisionError):
                    continue
        if not changed:
            break
    return env


def assignments_agree(d, seed, recipes, real, t):
    """Build a sample at the current precision without freezing an algebraic root early."""
    env = assignment(d, seed, recipes, real)
    def serial_scalar(z):
        q = fraction(z)
        return str(q) if q is not None else mp.nstr(z, mp.mp.dps)
    def serial(z):
        if mp.im(z):
            # Sample.at_precision expects decimal components for complex rationals.
            return [mp.nstr(mp.re(z), mp.mp.dps), mp.nstr(mp.im(z), mp.mp.dps)]
        return serial_scalar(mp.re(z))
    return Sample({p: serial(z) for p,z in env.items() if p is not None}, seed.functions, t, seed.holes)


def chart_points(d, sample, real, generic, limit, seed_index):
    """Seed bounded real charts from polynomial arguments' boundary preimages.

    The local evaluator still checks every primitive and its neighborhood;
    e.g. a zero of a denominator or an isolated real value is not a chart.
    """
    from range_sampling import notation, parts
    if not real and seed_index % 2:
        return generic[:limit]
    env, _ = sample.at_precision(d, real)
    x = d['x']
    boundaries = set()
    for e in walk(parts(d)):
        if e[0] == 'pow':
            a, levels = e[1], (0,)
        elif e[0] == 'app1' and e[1] in ('ln', 'arcsin', 'arccos', 'arccosh', 'arctanh'):
            a, levels = e[2], (0,) if e[1] == 'ln' else (-1, 1)
        elif e[:2] == ('app2', 'root'):
            a, levels = e[2], (0,)
        elif e[:2] == ('app2', 'div'):
            a, levels = e[3], (0,)
        else:
            continue
        try:
            p = polynomial(inst(a, sample.functions), x, env, real)
        except (NoValue, Unsupported, ValueError, ZeroDivisionError):
            continue
        if p is None or not 2 <= len(p) <= 3 or any(mp.im(z) or not mp.isfinite(z) for z in p):
            continue
        p = list(map(mp.re, p))
        for k in levels:
            a0, b = p[0] - k, p[1]
            if len(p) == 2 and not near(b):
                boundaries.add(-a0 / b)
            elif len(p) == 3 and not near(p[2]):
                rad = b*b - 4*p[2]*a0
                if rad >= 0:
                    boundaries.update((-b + s*mp.sqrt(rad)) / (2*p[2]) for s in (-1, 1))
    if not boundaries:
        return generic[:limit]
    cuts = sorted(boundaries)
    points = [cuts[0] - 1, *((a+b)/2 for a,b in zip(cuts, cuts[1:]) if not near(a,b)), cuts[-1] + 1]
    if not real:
        points = [p + mp.j/4 for p in points]
    k = seed_index % len(points)
    special = tuple(notation(z) for z in points[k:] + points[:k])
    return (*generic[:limit//2], *special, *generic[limit//2:])[:limit]
