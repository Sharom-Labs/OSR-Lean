"""Construct replayable parameters from the written conditions, then look for an open chart."""
from dataclasses import dataclass
from math import gcd
import random

import mpmath as mp

from range_conditions import holds, inst, polynomial, rational_quotient
from range_sampling import Sample, spec_value, symbols, walk
from range_statements import Unsupported
from range_values import IRRATIONAL, Function, NoValue, fraction, freeze, near, variables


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


def chosen_controls(conditions, params, rng):
    """Repair a single disjunct per clause; still check the original condition."""
    def choose(c):
        if c[0] == 'or':
            return choose(rng.choice(c[1:]))
        if c[0] == 'and':
            return ('and', *map(choose, c[1:]))
        return c
    return [(c, names) for c, names in controls([choose(c) for c in conditions], params) if names]


def difference(c):
    return c[1] if len(c) == 2 else ('app2', 'sub', c[1], c[2])


def fold_coefficients(e):
    """Expose symbolic coefficients of the constructed dense polynomial charts."""
    if not isinstance(e, tuple) or not e:
        return e
    if e[:2] == ('bind', 'rubi1#Coeff') and e[4][0][0] == 'int':
        _, _, x, (body,), ((_, j),) = e

        def coeff(t):
            if x not in variables(t):
                return t if j == 0 else ('int', 0)
            if t == ('var', x):
                return ('int', int(j == 1))
            if t[:2] == ('pow', ('var', x)) and t[2][0] == 'int' and t[2][1] >= 0:
                return ('int', int(j == t[2][1]))
            if t[0] == 'app2':
                op, a, b = t[1:]
                if op in ('add', 'sub'):
                    return ('app2', op, coeff(a), coeff(b))
                if op == 'mul':
                    if x not in variables(a):
                        return ('app2', 'mul', a, coeff(b))
                    if x not in variables(b):
                        return ('app2', 'mul', coeff(a), b)
            raise Unsupported('coefficient is not of a constructed polynomial')

        try:
            return coeff(body)
        except Unsupported:
            pass
    return tuple(fold_coefficients(a) for a in e)


def polynomial_fibres(d, fs, i):
    """Use independent coefficients where tests specify a polynomial degree."""
    x = d['x']
    arg = ('var', x)
    degrees = {}
    for c in walk(d['conditions']):
        if c[0] == 'eq':
            for lhs, rhs in (c[1:], c[:0:-1]):
                lhs = freeze(lhs)
                if lhs[:2] == ('bind', 'rubi1#Expon') and rhs[0] == 'int':
                    b, = lhs[3]
                    if b[0] == 'fn' and b[2] == (arg,) and 1 <= rhs[1] <= 12:
                        degrees[b[1]] = rhs[1]
    coeffs = set()
    for name, degree in sorted(degrees.items()):
        if name not in fs:
            continue
        body = ('app2', 'mul', ('int', (-1 if i % 3 == 1 else 1) * (1 + i % 3)),
                ('pow', arg, ('int', degree)))
        for j in range(degree):
            coeffs.add(k := f'<chart-{name}:{j}>')
            monomial = ('var', k) if j == 0 else ('app2', 'mul', ('var', k), ('pow', arg, ('int', j)))
            body = ('app2', 'add', body, monomial)
        fs[name] = Function(x, body)
    return coeffs


def project(proj, env, fs, real):
    """Solve an affine or quadratic slice; choose a signed offset for inequalities."""
    c, param = proj.condition, proj.parameter
    expr = difference(c)
    target = mp.mpf(proj.offset) / 2 if c[0] in ('gt', 'ge', 'ne', 'int', 'nint') else 0
    if c[0] in ('eq', 'ge', 'gt'):
        for lhs, rhs in (c[1:], c[:0:-1]) if c[0] == 'eq' else (c[1:],):
            if freeze(lhs) == ('head', 'rubi1#Denominator', (('var', param),)) and rhs[0] == 'int':
                denominator = rhs[1] + (0 if c[0] == 'eq' else proj.route + int(c[0] == 'gt'))
                if not 1 <= denominator <= 1000:
                    return False
                # Every congruent numerator is coprime to the chosen denominator.
                candidate = mp.mpf(proj.offset * denominator + 1) / denominator
                env[param] = candidate
                if IRRATIONAL in env:
                    env[IRRATIONAL] -= {param}
                return True
    root_index = 1
    if c[0] in ('int', 'nint') and freeze(expr)[:2] == ('app2', 'root'):
        radicand, index = expr[2:]
        if index[0] == 'int' and 1 <= index[1] <= 8 and target > 0:
            # Build a positive root of the desired order rather than trying
            # mostly nonsquare radicands. Check the actual written root below.
            root_index = index[1]
            expr, target = radicand, target ** root_index
    expr = fold_coefficients(inst(expr, fs, total_vars=variables(c) | {
        e[2] for e in walk(c) if e[0] == 'bind'}))
    p = polynomial(expr, param, env, real)
    if p is None and c[0] in ('eq', 'int', 'nint'):
        # Solve the numerator after bringing a rational condition to one side.
        # A root at a pole is rejected by the original predicate below.
        if c[0] != 'eq':
            shift = ('app2', 'div', ('int', proj.offset ** root_index), ('int', 2 ** root_index))
            expr = ('app2', 'sub', expr, shift)
        p, _ = rational_quotient(expr, param, env, real)
        target = 0
    if p is None or not p or any(not mp.isfinite(z) for z in p):
        return False
    powers = [i for i, z in enumerate(p) if i and not near(z)]
    if not powers:
        return False
    # A quadratic in p^k is a quadratic in one monomial, not a generic
    # high-degree numerical root-finding problem.
    stride = gcd(*powers)
    if powers[-1] > 2 * stride:
        return False
    a, b = p[0], p[stride]
    g = p[2 * stride] if 2 * stride < len(p) else 0
    fibres = []
    if not near(g):
        rad = b*b - 4*(a - target)*g
        if not real or rad >= 0:
            fibres.extend((-b + sign * mp.sqrt(rad)) / (2*g) for sign in ((-1, 1) if proj.route else (1, -1)))
        if c[0] in ('gt', 'ge', 'ne'):
            # The requested offset can be unreachable even when the vertex
            # satisfies the original strict or non-strict inequality.
            fibres.append(-b / (2*g))
    elif not near(b):
        fibres.append((target - a) / b)
    if real and stride % 2 == 0 and c[0] in ('gt', 'ge', 'ne'):
        # A real even power ranges over [0, ∞); the endpoint may be the only
        # viable fallback when the requested offset lies beyond that range.
        fibres.append(mp.mpf(0))
    candidates = []
    for z in fibres:
        if stride == 1:
            candidates.append(z)
        elif not real:
            candidates.extend(mp.root(z, stride, (k + proj.route) % stride) for k in range(stride))
        elif stride % 2 or z >= 0:
            w = mp.sign(z) * mp.root(abs(z), stride)
            candidates.extend((-w, w) if stride % 2 == 0 and proj.route else
                              (w, -w) if stride % 2 == 0 else (w,))
    for y in candidates:
        trial = env | {param: mp.re(y) if real else y}
        if holds(c, trial, real, fs):
            env[param] = trial[param]
            if IRRATIONAL in env:
                env[IRRATIONAL] -= {param}
            return True
    return False


def concrete(x):
    v = ('var', x)
    sq = lambda w: ('pow', w, ('int', 2))
    add = lambda a, b: ('app2', 'add', a, b)
    return (v, add(sq(v), ('int', 1)), ('app1', 'sin', v), ('app1', 'exp', v),
            add(sq(('app2', 'sub', v, ('int', 1))), ('int', 2)))


def rational_chart_equations(name, a, b, i):
    """A choice of fibre for written equality/constancy, not a test simplifier."""
    if name == 'audit#RationalConstant':
        return a, ('int', (i % 5) + 1)
    if b == ('int', 0) and a[:2] == ('app2', 'add') and a[3][:3] == ('app2', 'mul', ('int', -1)):
        a, b = a[2], a[3][3]
    if a[0] == b[0] == 'pow' and a[2] == b[2] == ('int', 2):
        return a[1], b[1] if i % 2 == 0 else ('app1', 'neg', b[1])
    return a, b


def solve_unary_chart(a, b, x, fs):
    """Isolate one function value, holding the other concrete functions fixed."""
    at_x = ('var', x)
    targets = [e for e in walk(a) if e[0] == 'fn' and e[2] == (at_x,) and e[1] in fs]
    for target in dict.fromkeys(targets):
        f = target[1]
        if sum(e[:2] == target[:2] for e in walk((a, b))) != 1:
            continue
        if (body := isolate_value(a, b, target)) is None:
            continue
        try:
            # Freeze the other function samples so that assigning a later
            # chart cannot make this one recursive.
            body = inst(body, {k: v for k, v in fs.items() if k != f}, total_vars={x})
        except Unsupported:
            continue
        return f, Function(x, body)


def isolate_value(a, b, target):
    """Solve for a syntactically unique occurrence through field operations."""
    while a != target:
        if a[:2] == ('app1', 'neg'):
            a, b = a[2], ('app1', 'neg', b)
            continue
        if a[0] == 'pow' and a[2] == ('int', -1):
            a, b = a[1], ('app2', 'div', ('int', 1), b)
            continue
        if a[0] != 'app2' or a[1] not in ('add', 'sub', 'mul', 'div'):
            return None
        op, u, v = a[1:]
        if any(e == target for e in walk(u)):
            a, b = u, ('app2', {'add': 'sub', 'sub': 'add', 'mul': 'div', 'div': 'mul'}[op], b, v)
        else:
            a = v
            b = (('app2', 'sub', b, u) if op == 'add' else
                 ('app2', 'sub', u, b) if op == 'sub' else
                 ('app2', 'div', b, u) if op == 'mul' else ('app2', 'div', u, b))
    return b


def function_charts(d, fs, i):
    """Construct function samples demanded by an explicit identity or degree test."""
    x = d['x']
    at_x = ('var', x)

    def name(e):
        e = freeze(e)
        return e[1] if e[0] == 'fn' and e[2] == (at_x,) and isinstance(fs.get(e[1]), Function) else None

    for c in d['conditions']:
        if c[:2] in (('pred', 'audit#RationalIdentity'), ('pred', 'audit#RationalConstant')):
            a, *rest = map(freeze, c[3])
            b = rest[0] if rest else ('int', 0)
            if c[1] == 'audit#RationalConstant' and a[:2] == ('app2', 'mul') and a[3][0] == 'pow':
                p, inv = a[2:]
                q, order = inv[1:]
                if p[0] == q[0] == 'pow' and p[2] == q[2] and order == ('int', -1):
                    f, g = name(p[1]), name(q[1])
                    if f and g:
                        # The same base makes the quotient 1 for every order
                        # where the original powers and quotient are defined.
                        fs[f] = fs[g]
                        continue
            lhs, rhs = rational_chart_equations(c[1], a, b, i)
            chart = solve_unary_chart(lhs, rhs, x, fs) or solve_unary_chart(rhs, lhs, x, fs)
            if chart:
                f, formula = chart
                fs[f] = formula
                continue
        if c[:2] in (('pred', 'osr1#identity'), ('pred', 'osr1#agree'), ('pred', 'osr1#rewrites'),
                     ('pred', 'audit#RationalIdentity')):
            a, b = map(freeze, c[3])
            for lhs, rhs in ((a, b), (b, a)):
                if (c[1] in ('osr1#identity', 'audit#RationalIdentity') and rhs == ('int', 0) and
                        lhs[:2] == ('bind', 'rubi1#PolynomialRemainder') and
                        lhs[2] == x and lhs[4] == (at_x,)):
                    numerator, divisor = lhs[3]
                    f = name(numerator)
                    if f and not any(e[:2] == ('fn', f) for e in walk(divisor)):
                        factor = ('app2', 'add', ('pow', at_x, ('int', 1 + (i % 3))), ('int', i % 5 + 1))
                        fs[f] = Function(x, ('app2', 'mul', divisor, factor))
                        break
                f = name(lhs)
                if f and not any(e[0] in ('fn', 'bind') for e in walk(rhs)):
                    fs[f] = Function(x, freeze(rhs))
                    break
        elif c[:2] == ('pred', 'osr1#piecewiseLinear'):
            f = name(c[3][0])
            if f:
                j = sorted(fs).index(f) + 1
                fs[f] = Function(x, ('app2', 'add', ('int', i % 5 + j*j),
                    ('app2', 'mul', ('int', j if i % 2 else -j), at_x)))
        elif c[0] in ('eq', 'ge', 'gt'):
            pairs = (c[1:], c[:0:-1]) if c[0] == 'eq' else (c[1:],)
            for lhs, rhs in pairs:
                lhs = freeze(lhs)
                if (lhs[:2] not in (('bind', 'rubi1#Expon'), ('bind', 'audit#ExponMin')) or
                        rhs[0] != 'int' or not 0 <= rhs[1] <= 12):
                    continue
                b, = lhs[3]
                if b[0] != 'fn' or not isinstance(fs.get(b[1]), Function) or len(b[2]) != 1:
                    continue
                arg, = b[2]
                stride = (arg[2][1] if arg[:2] == ('pow', at_x) and arg[2][0] == 'int' else
                          1 if arg == at_x else 0)
                degree = rhs[1] + (int(c[0] == 'gt') + i % 3 if c[0] != 'eq' else 0)
                if not 1 <= stride <= 16 or degree % stride:
                    continue
                degree //= stride
                monomial = lambda j: ('pow', at_x, ('int', j)) if j else ('int', 1)
                if lhs[1] == 'audit#ExponMin':
                    tail = monomial(degree + 1 + i % 2)
                else:
                    tail = ('int', 1 + i % 3) if degree < 2 or i % 2 else at_x
                fs[b[1]] = Function(x, ('app2', 'add', monomial(degree), tail))
                break
    return fs


def seeds(d, real, n, *, refine=False, coupled=False, global_charts=False):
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
    choices = concrete(x)
    if refine:
        rng = random.Random(91412)
        # More signed rational values without turning an exact condition into
        # an approximate one. Prefer real scalars even in a complex chart.
        all_points += ('-1/100', '-1/8', '-4', '4', '8', '-8', '1/3', '-1/3')
    irrational = sorted({c[1][1] for c in walk(d['conditions']) if c[0] == 'nrat' and c[1][0] == 'var'})
    for i in range(n):
        v = choices[i % 5]
        fs = {f: (Function(x, v) if arities.get(f) == 1 and f not in forced and i % 8 != 0 else 1)
              for f in names}
        if global_charts:
            constants = ((2, 1), (1, 2), (3, 2), (-1, 2), (-2, 1), (3, 1), (1, 4))
            for j, f in enumerate(names):
                if arities[f] != 1 or f in forced:
                    continue
                num, den = constants[((i // 7) + j) % len(constants)]
                k = ('app2', 'div', ('int', num), ('int', den))
                if i % 7 < 3:
                    fs[f] = Function(x, k)
                elif i % 7 == 3:
                    fs[f] = Function(x, ('app2', 'mul', k, ('app1', 'sin', ('var', x))))
                else:
                    fs[f] = Function(x, choices[(i + j) % len(choices)])
        pool = ('1', '2', '1/2', '-1', '3/2', '3', '-2', '0', '-1/2', '1/4')
        if refine:
            pool += ('-5', '-4', '-3', '4', '5', '6', '-3/2', '-5/2', '5/2', '1/8', '-1/8')
            if i % 3 == 2:
                fs = {f: Function(x, choices[(i + j) % len(choices)]) if isinstance(a, Function) else a
                      for j, (f, a) in enumerate(fs.items())}
            fs = function_charts(d, fs, i)
        coeffs = polynomial_fibres(d, fs, i) if global_charts else set()
        params0 = {p: ('1' if i < 2 else rng.choice(pool) if i % 5 else pool[i % len(pool)]) for p in [*params, *sorted(coeffs)]}
        if not real and (i % 11 == 1 if refine else i % 4 == 1):
            for p in params:
                if p not in power_parameters and rng.randrange(3) == 0:
                    params0[p] = [str(rng.choice((-2, -1, 1, 2))), str(rng.choice((-1, 1)))]
        if refine and i % 3 != 2:
            for p in irrational:
                params0[p] = 'sqrt(2)' if i % 2 else '-sqrt(2)'
        order = chosen_controls(d['conditions'], params, rng) if refine else list(constructive)
        if coeffs:
            known = {freeze(c): names0 for c, names0 in order}
            for c, _ in controls(d['conditions'], params):
                if c[0] != 'eq':
                    continue
                captured = variables(inst(c, fs)) & coeffs
                if not captured:
                    continue
                if freeze(c) in known:
                    known[freeze(c)].extend(sorted(captured))
                else:
                    order.append((c, sorted(captured)))
        if i % 3:
            rng.shuffle(order)
        if coupled:
            rank = {'eq': 0, 'int': 1, 'nint': 2, 'gt': 3, 'ge': 3, 'ne': 4}
            order.sort(key=lambda entry: rank[entry[0][0]])
        recipes = []
        for c, names0 in order:
            names0 = sorted(names0, key=lambda p: p in power_parameters)
            # Try a different variable on each repeat. Prefer affine coefficient
            # variables over exponent parameters (the latter may be nonlinear).
            start = (i // 5) % len(names0)
            names0 = names0[start:] + names0[:start]
            ints = (-8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12) if refine else (-2, 0, 2, 4, 6)
            delta = {'gt': (2, 4, 1, 8)[i % 4] if refine else 2, 'ge': (0, 1, 2, 4)[i % 4] if refine else 0,
                     'ne': 1, 'int': ints[i % len(ints)], 'nint': (-3, -1, 1, 3)[i % 4]}.get(c[0], i % 7 - 3)
            recipes.append(tuple(Projection(c, p, i % 2, delta) for p in names0))
        holes = {h: '0' for h, _ in d['integrals']}
        start = i % len(all_points)
        yield Sample(params0, fs, all_points[start], holes), recipes, all_points[start:] + all_points[:start]


def assignment(d, seed, recipes, real, *, coupled=False):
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
    if coupled and not all(satisfied(r[0], env, seed.functions, real) for r in recipes):
        budget = [48]
        rank = {'eq': 0, 'int': 1, 'nint': 2, 'gt': 3, 'ge': 3, 'ne': 4}
        planned = sorted(recipes, key=lambda r: (rank[r[0].condition[0]], len(r)))

        def search(start, fixed):
            if len(fixed) == len(recipes):
                return start
            choices = planned[len(fixed)]
            if satisfied(choices[0], start, seed.functions, real):
                found = search(start, [*fixed, choices[0]])
                if found is not None:
                    return found
            for p in choices:
                if not budget[0]:
                    break
                budget[0] -= 1
                candidate = start.copy()
                try:
                    ok = project(p, candidate, seed.functions, real)
                except (NoValue, Unsupported, ValueError, TypeError, ZeroDivisionError):
                    continue
                if candidate == start or not ok or not all(
                        satisfied(previous, candidate, seed.functions, real) for previous in fixed):
                    continue
                found = search(candidate, [*fixed, choices[0]])
                if found is not None:
                    return found
            return None

        return search(seed.at_precision(d, real)[0], []) or env
    return env


def satisfied(proj, env, fs, real):
    try:
        return holds(proj.condition, env, real, fs)
    except (NoValue, Unsupported, ValueError, TypeError, ZeroDivisionError):
        return False


def assignments_agree(d, seed, recipes, real, t, *, coupled=False):
    """Build a sample at the current precision without freezing an algebraic root early."""
    env = assignment(d, seed, recipes, real, coupled=coupled)
    def serial_scalar(z):
        q = fraction(z)
        return str(q) if q is not None else mp.nstr(z, mp.mp.dps)
    def serial(z):
        if mp.im(z):
            # Sample.at_precision expects decimal components for complex rationals.
            return [mp.nstr(mp.re(z), mp.mp.dps), mp.nstr(mp.im(z), mp.mp.dps)]
        return serial_scalar(mp.re(z))
    def spec(p, z):
        original = seed.params[p]
        return original if p in env.get(IRRATIONAL, ()) and z == spec_value(original) else serial(z)
    return Sample({p: spec(p, z) for p, z in env.items() if p not in (None, IRRATIONAL)},
                  seed.functions, t, seed.holes)


def boundary_preimages(p, level):
    """Invert a linear or quadratic polynomial in a single monomial of x."""
    powers = [j for j, a in enumerate(p) if j and not near(a)]
    stride = gcd(*powers)
    if not stride or powers[-1] > 2*stride:
        return ()
    a, b = p[0] - level, p[stride]
    c = p[2*stride] if 2*stride < len(p) else 0
    if near(c):
        roots = [-a / b] if not near(b) else []
    else:
        rad = b*b - 4*a*c
        roots = [(-b + sign*mp.sqrt(rad))/(2*c) for sign in (-1, 1)] if rad >= 0 else []
    out = []
    for z in roots:
        if stride % 2 == 0 and z < 0:
            continue
        u = mp.sign(z) * mp.root(abs(z), stride)
        out.extend((u, -u) if stride % 2 == 0 else (u,))
    return out


def chart_points(d, sample, real, generic, limit, seed_index, *, refine=False, result_chart=False):
    """Seed bounded real charts from polynomial arguments' boundary preimages.

    The local evaluator still checks every primitive and its neighborhood;
    e.g. a zero of a denominator or an isolated real value is not a chart.
    """
    from range_sampling import notation, parts
    if not refine and not real and seed_index % 2:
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
        if p is None or len(p) < 2 or any(mp.im(z) or not mp.isfinite(z) for z in p):
            continue
        p = list(map(mp.re, p))
        for k in levels:
            boundaries.update(boundary_preimages(p, k))
    if not boundaries and not refine:
        return generic[:limit]
    cuts = sorted(boundaries)
    points = ([cuts[0] - 1, *((a+b)/2 for a,b in zip(cuts, cuts[1:]) if not near(a,b)), cuts[-1] + 1]
              if cuts else [])
    if not real:
        points = [p + mp.j/4 for p in points]
    k = seed_index % len(points) if points else 0
    special = tuple(notation(z) for z in points[k:] + points[:k])
    ranked = (*generic[:limit//2], *special, *generic[limit//2:])
    if not refine:
        return ranked[:limit]
    from range_sampling import spec_value
    from range_values import value
    good, bad = [], []
    for point in ranked:
        if point in good or point in bad:
            continue
        t = spec_value(point)
        try:
            point_env = env | {x: t}
            fs = sample.functions
            value(d['body'], point_env, real, fs, {x})
            if result_chart:
                subst = dict(d['substs'])
                for h, b in d['integrals']:
                    at = value(subst[h], point_env, real, fs, {x}) if h in subst else t
                    value(b, env | {x: at}, real, fs, {x})
                anchors = {h: spec_value(sample.holes[h]) for h, _ in d['integrals']}
                value(d['result'], point_env | anchors, real, fs, {x, *anchors})
        except (NoValue, Unsupported, ValueError, ZeroDivisionError):
            bad.append(point)
        else:
            good.append(point)
            if len(good) == limit:
                return good
    return (good + bad)[:limit]
