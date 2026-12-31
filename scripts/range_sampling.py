"""Find reproducible local derivative discrepancies and out-of-condition candidates."""
from collections import Counter
from dataclasses import dataclass, field
import json
import random
import time

import mpmath as mp

from range_conditions import holds
from range_statements import Unsupported
from range_values import IRRATIONAL, IRRATIONAL_LITERALS, Function, NoValue, near, slit, value, variables


POINTS = ('0.37', '-0.63', '1.71', '-2.3', '4.4', '0.019', '0.8')
POOL = (-6, -4, -3, -2, -1, 0, 0, 1, 2, 2, 3, 4, 5, 6)


def walk(e):
    if isinstance(e, (tuple, list)) and e:
        if isinstance(e[0], str):
            yield e
        for sub in e:
            yield from walk(sub)


def parts(d):
    return [d['body'], d['result'], d['conditions'], list(dict(d['integrals']).values()),
            list(dict(d['substs']).values()), d['excluded'], d['offCutReal'], d['offCutComplex']]


def symbols(d):
    bound = {d['x'], *dict(d['integrals'])}
    return sorted(variables(parts(d)) - bound), sorted({e[1] for e in walk(parts(d)) if e[0] == 'fn'})


def spec_value(spec):
    if isinstance(spec, str) and spec in IRRATIONAL_LITERALS:
        return IRRATIONAL_LITERALS[spec]()
    if isinstance(spec, list):
        return mp.mpc(*(mp.mpf(p) for p in spec))
    if isinstance(spec, str) and '/' in spec:
        p, q = spec.split('/', 1)
        return mp.mpf(p) / mp.mpf(q)
    return mp.mpf(spec)


def notation(z):
    def decimal(x):
        return mp.nstr(x, mp.mp.dps)
    return [decimal(mp.re(z)), decimal(mp.im(z))] if mp.im(z) else decimal(mp.re(z))


@dataclass
class Sample:
    params: dict
    functions: dict
    x: str | list
    holes: dict = field(default_factory=dict)
    boundary: int | None = None

    def at_precision(self, d, real):
        env = {k: spec_value(z) for k, z in self.params.items()}
        t = spec_value(self.x)
        if real and (mp.im(t) or any(mp.im(z) for z in env.values())):
            raise Unsupported('nonreal replay assignment for the real domain')
        if real:
            env = {k: mp.re(z) for k, z in env.items()}
            t = mp.re(t)
        irr = frozenset(k for k, v in self.params.items() if isinstance(v, str) and v in IRRATIONAL_LITERALS)
        env[None] = frozenset(env) - irr
        if irr:
            env[IRRATIONAL] = irr
        if self.boundary is not None:
            i = self.boundary
            c = d['conditions'][abs(i) - 1]
            if c[0] == 'or':
                c = c[1]
            solve(c, env, self.functions, real)
        return env, t

    def serialise(self):
        return {'x': self.x, 'params': self.params, 'holes': self.holes, 'boundary': self.boundary,
                'functions': {k: {'x': v.x, 'body': v.body} if isinstance(v, Function) else v
                              for k, v in self.functions.items()}}

    @classmethod
    def from_dict(cls, o):
        return cls(o['params'], {k: Function(v['x'], _expr(v['body'])) if isinstance(v, dict) else v
                                  for k, v in o.get('functions', {}).items()},
                   o['x'], o.get('holes', {}), o.get('boundary'))


def _expr(e):
    return tuple(map(_expr, e)) if isinstance(e, list) else e


def solve(c, env, fs, real):
    if c[0] not in ('eq', 'ne', 'gt', 'ge'):
        return
    a, b = c[1:]
    for v in sorted(variables(c) & env.keys()):
        try:
            y, z, w, t = (value(a, env | {v: mp.mpf(k)}, real, fs) - value(b, env | {v: mp.mpf(k)}, real, fs)
                          for k in (0, 1, 2, -1))
        except NoValue:
            continue
        slope = z - y
        if not near(slope) and near(w, z + slope) and near(t, y - slope):
            root = -y / slope
            trial = env | {v: root}
            try:
                if near(value(a, trial, real, fs), value(b, trial, real, fs)):
                    env[v] = root
                    env[None] -= {v}
                    if IRRATIONAL in env:
                        env[IRRATIONAL] -= {v}
                    return
            except NoValue:
                continue


def examples(d, real, count):
    vs, fs = symbols(d)
    rng = random.Random(721)
    xvar = ('var', d['x'])
    equations = [i for i, c in enumerate(d['conditions'], 1) if c[0] == 'eq']
    boundaries = [i for i, c in enumerate(d['conditions'], 1) if c[0] in ('ne', 'ge', 'gt')]
    special = [i for i, c in enumerate(d['conditions'], 1) if c[0] in ('defined', 'offCutComplex')]
    for n in range(count):
        params = {v: str(rng.choice(POOL) / 2) for v in vs}
        if n < 3:
            params = {v: str(n) for v in vs}
        if not real and n % 4 in (0, 3):
            params = {v: [s, str(rng.choice(POOL) / 2)] if rng.randrange(3) == 0 else s for v, s in params.items()}
        funcs = {f: (Function(d['x'], xvar) if n % 3 == 0 else 1 if n % 3 == 1 else
                     Function(d['x'], ('app2', 'add', ('int', 2), ('pow', xvar, ('int', 2))))) for f in fs}
        if n % 5 in (0, 1):
            for c in d['conditions']:
                if c[:2] == ('pred', 'osr1#rewrites'):
                    a, b = c[3]
                    for dest, src in ((b, a), (a, b)):
                        if dest[0] == 'fn' and list(dest[2]) == [xvar] and not any(
                                e[:2] == dest[:2] for e in walk(src)):
                            funcs[dest[1]] = Function(d['x'], src)
                            break
        projection = equations if n % 4 != 2 else boundaries
        i = rng.choice(projection) if projection else None
        if special and n % 7 == 5:
            c = d['conditions'][rng.choice(special) - 1]
            for v in variables(c) & params.keys():
                params[v] = '0'
        for j in range(2):
            x = POINTS[(n * 2 + j) % len(POINTS)]
            if not real and (n + j) % 3 == 0:
                x = [x, '0.29' if n % 2 else '-0.42']
            yield Sample(params, funcs, x, {h: str(rng.choice((-2, 1, 2, 3))) for h, _ in d['integrals']}, i)


def local(d, s, real, respect_cuts=True, step_power=1, check_continuity=False):
    """Return local evidence, including a reason for a failure to compare.

    Approximate residual primitives by their first jets. They contribute their derivative
    evaluated at the substitution point, not the residual integrand evaluated at x.
    Evaluate the whole expression on each jet, so a variable coefficient of a hole is tested.
    """
    env, t = s.at_precision(d, real)
    x, fs = d['x'], s.functions
    anchor = env | {x: t}
    varying = {x, *dict(d['integrals'])}

    def ev(e, p):
        return value(e, p, real, fs, varying)

    def allowed(p):
        return all(point_passes(kind, e, p, fs, real, varying) for kind, e in point_guards(d, real))

    step = mp.mpf(10) ** -(mp.mp.dps // 5 * step_power)
    shifts = [step, -step] if real else [step, -step, step * mp.j, -step * mp.j]
    points = [anchor | {x: t + h} for h in [0, *shifts]]
    try:
        if respect_cuts and any(not allowed(p) for p in points):
            return 'excluded', None
    except NoValue:
        return 'excluded', None
    try:
        source, *nearby_source = [ev(d['body'], p) for p in points]
    except NoValue as exc:
        return 'no source neighborhood', {'reason': str(exc)}
    def continuous(center, nearby):
        eps = mp.mpf(10) ** -(mp.mp.dps // 10) * (1 + abs(center))
        return all(abs(z - center) <= eps for z in nearby)

    if check_continuity and not real and not continuous(source, nearby_source):
        return 'source branch discontinuity', {'source': notation(source)}
    try:
        subst = dict(d['substs'])
        for h, b in d['integrals']:
            if h not in s.holes:
                raise Unsupported(f'no primitive anchor value for {h}')
            h0 = spec_value(s.holes[h])
            args = [ev(subst[h], p) if h in subst else p[x] for p in points]
            slope = ev(b, points[0] | {x: args[0]})
            residual = []
            for p, a, delta in zip(points[1:], args[1:], shifts):
                residual.append(ev(b, p | {x: a}))
                if h in subst:
                    # A stationary substitution can map an entire source neighborhood
                    # to one side of a boundary. Check the residual's own neighborhood.
                    residual.append(ev(b, points[0] | {x: args[0] + delta}))
            if check_continuity and not real and not continuous(slope, residual):
                return 'residual branch discontinuity', {'primitive': h, 'source': notation(source)}
            for p, a in zip(points, args):
                p[h] = h0 + (a - args[0]) * slope
        center, *nearby = [ev(d['result'], p) for p in points]
    except NoValue as exc:
        return 'no result neighborhood', {'source': notation(source), 'reason': str(exc)}
    derivs = [(a - center) / h for a, h in zip(nearby, shifts)]
    eps = mp.mpf(10) ** -(mp.mp.dps // 10) * (1 + abs(source))
    roundoff = max(abs(v) for v in [center, *nearby]) * mp.eps / step
    if roundoff > eps / 100:
        raise Unsupported('derivative cancellation exceeds the available precision')
    errors = [abs(j - source) for j in derivs]
    status = 'matches' if max(errors) <= eps else 'mismatch'
    if status == 'mismatch' and step_power == 1:
        refined, detail = local(d, s, real, respect_cuts, step_power=2, check_continuity=check_continuity)
        if refined == 'matches':
            return refined, detail
        if refined == 'mismatch':
            fine = list(map(spec_value, detail['derivatives']))
            if any(abs(a - b) > max(eps, abs(b - source)) / 8 for a, b in zip(derivs, fine)):
                raise Unsupported('derivative did not stabilize under step refinement')
            return refined, detail
    return status, {'source': notation(source), 'result': notation(center), 'derivatives': list(map(notation, derivs))}


@dataclass
class Scan:
    counts: Counter = field(default_factory=Counter)
    missing: Counter = field(default_factory=Counter)
    inside_failure: dict | None = None
    outside: dict = field(default_factory=dict)
    ended: bool = False

    def reason(self):
        count = ', '.join(f'{k}: {v}' for k, v in sorted(self.counts.items())) or 'no comparable sample'
        gaps = '; '.join(f'{k} ({v})' for k, v in self.missing.most_common(3))
        return f'{count}; finite samples do not establish exactness' + (f'; {gaps}' if gaps else '')


def point_guards(d, real):
    return ([('nonzero', e) for e in d['excluded']] +
            [('positive' if real else 'off cut', e) for e in d['offCutReal' if real else 'offCutComplex']])


def point_passes(kind, e, env, fs, real, varying):
    try:
        z = value(e, env, real, fs, varying)
    except NoValue:
        return False
    if kind == 'nonzero':
        return not near(z)
    return z > 0 if kind == 'positive' else slit(z)


def state(d, s, real):
    env, t = s.at_precision(d, real)
    fs = s.functions
    x = d['x']
    false = {i for i, c in enumerate(d['conditions']) if not holds(c, env, real, fs)}
    for i, (kind, e) in enumerate(point_guards(d, real), len(d['conditions'])):
        if not point_passes(kind, e, env | {x: t}, fs, real, {x, *dict(d['integrals'])}):
            false.add(i)
    return frozenset(false)


def probe(d, s, real, digits, groups, out):
    with mp.workdps(36):
        false = state(d, s, real)
        targets = [g for g in groups if g and false <= g and g not in out.outside] if false else []
        if false and not targets:
            out.counts['outside untracked'] += 1
            return
        status, _ = local(d, s, real, respect_cuts=not false)
        out.counts[f'{"outside" if false else "inside"} {status}'] += 1
        if not (not false and status in ('mismatch', 'no result neighborhood') or targets and status == 'matches'):
            return
    with mp.workdps(digits):
        if state(d, s, real) != false:
            out.missing['condition classification unstable at higher precision'] += 1
            return
        again, detail = local(d, s, real, respect_cuts=not false)
        if status != again:
            out.missing['derivative/domain classification unstable at higher precision'] += 1
            return
        witness = s.serialise() | {'observation': again, 'values': detail, 'digits': digits,
                                   'failed conditions': sorted(false)}
        if false:
            for g in targets:
                out.outside[g] = witness
        else:
            out.inside_failure = witness


def scan(d, real, groups, count, digits, deadline, out=None):
    out = Scan() if out is None else out
    if d['shape'] not in ('antideriv', 'antiderivRec', 'antiderivSubst', 'antiderivShared'):
        out.missing[f'unsupported rule shape {d["shape"]}'] += 1
        return out
    for s in examples(d, real, count):
        if time.process_time() >= deadline:
            out.missing['time budget exhausted'] += 1
            break
        try:
            probe(d, s, real, digits, groups, out)
        except Unsupported as exc:
            out.missing[str(exc)] += 1
        if out.inside_failure is not None or len(out.outside) == len(groups) and out.counts['inside matches'] >= 2:
            break
    out.ended = True
    return out


def witness_json(data):
    return json.dumps(data, ensure_ascii=False, separators=(',', ':'))
