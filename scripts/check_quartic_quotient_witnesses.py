#!/usr/bin/env python3
"""Derivative probes for the signed quartic quotient paths (no stored answers)."""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import comb, isqrt, prod
from hashlib import sha256
import re
import sqlite3

import mpmath as mp
import sympy as sp

from check_lambert_w_extension import CORPUS, evaluate, normalize as normalize_downvalue
from check_rubi_extension import read_rules
from rubi_extension_match import WrittenConditionExcluded, at, eval_term, match, mul
from rubi_restated import term


def freeze(node):
    return tuple(map(freeze, node)) if isinstance(node, list) else node


def contains(node, symbol):
    return node == symbol or isinstance(node, list) and any(contains(n, symbol) for n in node[1:])


def number(node):
    if isinstance(node, int):
        return Fraction(node)
    head, *args = node
    if head == 'Multiply':
        return prod(map(number, args))
    if head == 'Power':
        return number(args[0]) ** int(number(args[1]))
    raise ValueError(node)


def factors(node, mult=Fraction(1)):
    if isinstance(node, list):
        head, *args = node
        if head == 'Multiply' and mult.denominator == 1:
            for a in args:
                yield from factors(a, mult)
            return
        if head == 'Power' and mult.denominator == 1:
            if args[1] == 'q' and mult == 1:
                yield args[0], 'q'
            else:
                yield from factors(args[0], mult * number(args[1]))
            return
        if head == 'Sqrt' and mult.denominator == 1:
            yield args[0], mult / 2
            return
    yield node, mult


def polynomial(node, env, x):
    if isinstance(node, (int, Fraction)):
        return sp.Rational(node)
    if isinstance(node, str):
        return x if node == 'x' else sp.sympify(env.get(node, sp.Symbol(node)))
    head, *args = node
    a = [polynomial(z, env, x) for z in args]
    return {'Add': sp.Add, 'Multiply': sp.Mul, 'Power': sp.Pow}[head](*a)


def normalize(body, env, t):
    x = sp.Dummy('x')
    result = {'m': 0}
    for base, order in factors(body):
        if base == 1:
            continue
        if base == 'x' and order % 2 == 0:
            result['m'] += int(order / 2)
            continue
        name = next((k for s, k in [('A', 'P'), ('a', 'T'), ('d', 'D')] if contains(base, s)), None)
        if name is None or name in result:
            raise ValueError(f'unrecognized source factor {base}')
        ts = sp.Poly(polynomial(base, env, x), x).terms()
        if any(i % 2 for (i,), _ in ts):
            raise ValueError('not an even polynomial')
        result[name] = sum(v * t ** (i // 2) for (i,), v in ts)
        result[name + '_order'] = order
    return result


def partial_fractions(source, t):
    """Exact division followed by Taylor coefficients at each distinct pole."""
    n, d = map(lambda a: sp.Poly(a, t), sp.fraction(sp.cancel(source)))
    poly, proper = n.div(d)
    roots = sp.roots(d)
    if sum(roots.values()) != d.degree():
        raise ValueError('poles not split')
    terms = []
    for r, multiplicity in roots.items():
        field = sp.QQ.algebraic_field(r) if not r.is_Rational else sp.QQ
        shift = sp.Poly(t+r, t, domain=field)
        a = proper.set_domain(field).compose(shift).rep
        b = d.set_domain(field).compose(shift).exquo(sp.Poly(t**multiplicity, t, domain=field)).rep
        c = []
        for i in range(multiplicity):
            c.append((a.nth(i) - sum((b.nth(i-j)*v for j, v in enumerate(c)), field.zero)) / b.nth(0))
        terms.extend((r, multiplicity-i, field.to_sympy(v)) for i, v in enumerate(c) if v)
    return poly, terms


def numeric(z):
    a, b = sp.N(z, mp.mp.dps + 5).as_real_imag()
    return mp.mpc(str(a), str(b)) if b else mp.mpf(str(a))


def rational_primitive(source, t, anchor, *, real):
    poly, poles = partial_fractions(source, t)
    powers = [(i+1, numeric(v)/(i+1)) for (i,), v in poly.terms()]
    powers_at_poles = [(numeric(r), 1-n, numeric(v)/(1-n)) for r, n, v in poles
                       if n > 1 and (not real or r.is_real)]
    repeated_pairs = [(numeric(r), n-1, numeric(v)/(1-n)) for r, n, v in poles
                      if real and n > 1 and sp.im(r) > 0]
    logs = {r: numeric(v) for r, n, v in poles if n == 1}
    simple = [(numeric(r), a) for r, a in logs.items() if not real or r.is_real]
    pairs = [(numeric(r), a) for r, a in logs.items() if real and sp.im(r) > 0]

    def primitive(z):
        s = (mp.fsum(a*z**i for i, a in powers) +
             mp.fsum(a*(z-r)**i for r, i, a in powers_at_poles) +
             mp.fsum(a*mp.log((z-r)/(anchor-r)) for r, a in simple))
        for r, a in pairs:
            # Pair conjugate coefficients in the real field; no cut crossing.
            gap = z - r.real
            s += a.real*mp.log(gap**2+r.imag**2)-2*a.imag*mp.atan(gap/r.imag)
        for r, n, a in repeated_pairs:
            gap, height = z-r.real, r.imag
            numerator = mp.fsum(comb(n, k)*gap**(n-k)*height**k*
                                (a.real, -a.imag, -a.real, a.imag)[k % 4] for k in range(n+1))
            s += 2*numerator/(gap**2+height**2)**n
        return s

    return primitive


def conic(data, t, x, *, real):
    D, T, P = (data[k] for k in ('D', 'T', 'P'))
    d, e = D.subs(t, 0), D.diff(t)
    m, j = data['m'], int(data['D_order'] + Fraction(1, 2))
    w = t**m*P*D**j/T**2
    # z = x / √D, t = d z²/(1-e z²), dx/√D = dz/(1-e z²).
    R = sp.cancel(w.subs(t, d*t*t/(1-e*t*t))/(1-e*t*t))
    d0, e0 = numeric(d), numeric(e)

    def chart(v):
        return v/mp.sqrt(d0+e0*v*v)

    F = rational_primitive(R, t, chart(x), real=real)
    return lambda v: F(chart(v))


def symbolic(data, t, q):
    D, T, P = (data[k] for k in ('D', 'T', 'P'))
    m = data['m']
    poly, poles = partial_fractions(t**m*P/T**2, t)
    d, e = map(numeric, (D.subs(t, 0), D.diff(t)))
    pieces = [(i, 0, 0, numeric(v)) for (i,), v in poly.terms() if v]
    pieces += [(0, n, numeric(1/r), numeric(v/(-r)**n)) if r else (-n, 0, 0, numeric(v))
               for r, n, v in poles]

    def primitive(v):
        z = v*v
        return d**q*mp.fsum(a*v*z**i/(2*i+1)*mp.appellf1(mp.mpf(i)+mp.mpf('.5'), -q, n,
                            mp.mpf(i)+mp.mpf('1.5'), -e*z/d, k*z) for i, n, k, a in pieces)

    return primitive


def check(body, params, f, x, direction=1):
    want = evaluate(freeze(body), params | {'x': x})
    got = mp.diff(f, x, direction=direction)
    error = abs(got-want)/max(1, abs(want))
    if not mp.isfinite(error) or error > mp.mpf('1e-48'):
        raise AssertionError(f'at {x}: {got} vs {want} (relative error {error})')


def elliptic_weight(data, t):
    D, T, P = (data[k] for k in ('D', 'T', 'P'))
    m, j, k = data['m'], *(int(data[r] + Fraction(1, 2)) for r in ('D_order', 'T_order'))
    d, e = D.subs(t, 0), D.diff(t)
    u = sp.Dummy('u')
    inv = (1-d*u)/(e*u)
    cubic = sp.cancel(u**3 * (t*T).subs(t, inv))
    weight = sp.cancel((-t**m*P*D**j*T**k/(2*e)).subs(t, inv))
    return u, cubic, weight


def hermite(weight, cubic, u):
    """Reduce an exact rational witness by pole excess and polynomial degree."""
    from collections import defaultdict

    poly, terms = partial_fractions(weight, u)
    top = defaultdict(lambda: sp.S.Zero, {i: v for (i,), v in poly.terms()})
    boundary, residual, excess = 0, 0, 0
    F = sp.Poly(cubic, u)
    for r in dict.fromkeys(r for r, _, _ in terms):
        f = [sp.expand(F.diff((u, i)).eval(r)/sp.factorial(i)) for i in range(4)]
        branch = f[0] == 0
        tip = f[1] if branch else f[0]
        if tip == 0:
            raise ValueError('singular cubic')
        coeff = defaultdict(lambda: sp.S.Zero, {-n: v for p, n, v in terms if p == r})
        for n in range(-min(coeff), 0 if branch else 1, -1):
            value = coeff[-n]
            if not value:
                continue
            k = n if branch else n-1
            scale = (sp.Rational(1, 2)-k)*tip if branch else -k*tip
            a = sp.expand(value/scale)
            boundary += a/(u-r)**k
            for i, v in enumerate(f):
                coeff[i-k-1] = sp.expand(coeff[i-k-1] - a*v*(sp.Rational(i, 2)-k))
            excess += 1
        for i, v in coeff.items():
            if i < 0 and v:
                residual += v*(u-r)**i
            elif i >= 0:
                for (j,), w in sp.Poly(v*(u-r)**i, u).terms():
                    top[j] += w
    for deg in range(max(top), 1, -1):
        value = top[deg]
        if not value:
            continue
        n = deg-2
        a = value/((n+sp.Rational(3, 2))*F.LC())
        boundary += a*u**n
        for (i,), v in F.terms():
            if i+n > 0:
                top[i+n-1] -= a*v*(n+sp.Rational(i, 2))
        excess += 1
    residual += top[0]+top[1]*u
    remainder = sp.Poly(sp.cancel(u*residual, extension=True), u)
    if remainder.degree() > 2:
        raise AssertionError('unreduced cubic weight')
    if sp.cancel(weight-cubic*sp.diff(boundary, u)-sp.diff(cubic, u)*boundary/2-residual, extension=True) != 0:
        raise AssertionError('invalid exact Hermite decomposition')
    return boundary, remainder, excess


@lru_cache(maxsize=256)
def prepare_cubic(data_items, t):
    u, cubic, weight = elliptic_weight(dict(data_items), t)
    return u, cubic, *hermite(weight, cubic, u)


def split_moments(h0, h1, h2, center, delta, modulus, z):
    phi = mp.asin(z)
    F = mp.ellipf(phi, modulus)
    moments = (h0+h1*center)*F
    if h1:
        moments += h1*delta*(F-mp.ellipe(phi, modulus))/modulus
    if h2:
        moments += h2/center*mp.ellippi(-delta/center, phi, modulus)
    return moments


def split_order(roots, center):
    remaining = [r for r in roots if r != center]
    if all(r.is_real for r in remaining):
        # Prefer a branch on the accessible side of the old center.
        lower = [r for r in remaining if r < center]
        near = max(lower) if lower else min(remaining)
        other, = set(remaining) - {near}
        return near, other
    return tuple(sorted(remaining, key=sp.im))


def split_witness(data, t, at):
    """Local Legendre check on a split specialization, based at the old center.

    This is a derivative witness, not dispatch or a general cubic terminal.
    The sine argument is formed with x itself, not sqrt(x*x).
    """
    u, cubic, boundary, residual, steps = prepare_cubic(tuple(data.items()), t)
    D, T = data['D'], data['T']
    d, e = D.subs(t, 0), D.diff(t)
    center = 1/d
    lower, other = split_order(sp.roots(cubic), center)
    delta = lower - center
    modulus = numeric(delta / (other - center))
    scale = mp.sqrt(numeric(-e/(d*delta)))
    d0, e0 = numeric(d), numeric(e)
    c0, b = numeric(center), numeric(delta)
    h0, h1, h2 = (numeric(residual.nth(i)) for i in (1, 2, 0))
    tfn, stepfn = (sp.lambdify(y, src, 'mpmath') for y, src in ((t, T), (u, boundary)))

    def coord(x):
        lin = d0+e0*x*x
        z = scale*x/mp.sqrt(lin)
        return lin, z

    lin, z = coord(at)
    # Evaluate the ratio without dividing by the vanishing signed sheet.
    sheet_scale = mp.sqrt(tfn(at*at))/(lin*scale*mp.sqrt(1-z*z)*mp.sqrt(1-modulus*z*z))

    def primitive(x):
        lin, z = coord(x)
        moments = split_moments(h0, h1, h2, c0, b, modulus, z)
        boundary_value = stepfn(1/lin)*(x*mp.sqrt(lin)*mp.sqrt(tfn(x*x))/lin**2)
        return boundary_value + (2*b/sheet_scale)*moments

    return primitive, residual.nth(0), steps


@lru_cache(maxsize=1)
def cubic_kernels():
    prefix = 'rubiExtension01_02_02_04Cubic'
    wanted = {'First', 'Second', 'PoleMinusOne', 'PolePlusOne', 'PoleNegative', 'PolePositive'}
    kernels = {r.name.removeprefix(prefix): freeze(r.result) for r in read_rules()
               if r.name.startswith(prefix) and r.name.removeprefix(prefix) in wanted}
    assert set(kernels) == wanted
    return kernels


@lru_cache(maxsize=512)
def conjugate_moments(cubic, u, center, residual):
    root, = (z for z in sp.roots(cubic) if sp.im(z) > 0)
    lead = sp.Poly(cubic, u).LC()
    length = sp.sqrt((center-sp.re(root))**2+sp.im(root)**2)
    delta = sp.sign(lead)*length
    s = sp.simplify(-center/delta)
    kind = 'PolePlusOne' if s == 1 else 'PoleMinusOne' if s == -1 else 'PolePositive' if s > 0 else 'PoleNegative'
    scale, pos, b, g, k = map(numeric, (s, center, delta, sp.sqrt(abs(lead)*length**3),
                                    (1-sp.sign(lead)*(center-sp.re(root))/length)/2))
    h0, h1, h2 = (numeric(residual.nth(i)) for i in (1, 2, 0))
    kernels = cubic_kernels()
    first, second, pole = (eval_term(kernels[name], {}) for name in ('First', 'Second', kind))

    def moments(w):
        env = {'x': w, 'k': k, 's': scale}
        out = (h0+pos*h1)*evaluate(first, env)
        if h1:
            out += b*h1*evaluate(second, env)
        if h2:
            out += (h2/b)*evaluate(pole, env)
        return (b/g)*out

    return b, moments


def conjugate_witness(data, t):
    """Replay the existing real cubic moments in the signed original coordinate."""
    u, cubic, boundary, residual, steps = prepare_cubic(tuple(data.items()), t)
    D, T = data['D'], data['T']
    d, e = D.subs(t, 0), D.diff(t)
    b, moments = conjugate_moments(cubic, u, 1/d, residual)
    d0, e0 = numeric(d), numeric(e)
    scale = mp.sqrt(-e0/(d0*b))
    tfn, stepfn = (sp.lambdify(y, src, 'mpmath') for y, src in ((t, T), (u, boundary)))

    def primitive(x):
        lin = d0+e0*x*x
        w = scale*x/mp.sqrt(lin)
        return stepfn(1/lin)*x*mp.sqrt(lin)*mp.sqrt(tfn(x*x))/lin**2 + moments(w)

    return primitive, residual.nth(0), steps


def written_cubic_residual(result, u):
    cond, value, guard = result
    assert cond == 'ConditionalExpression' and at(value, 'Multiply')
    [subst] = (arg for arg in value[1:] if at(arg, 'Subst'))
    phase = mul(*(arg for arg in value[1:] if arg is not subst))
    _, integral, variable, chart = subst
    assert at(integral, 'Int') and variable == integral[2] == 'x'
    residual = normalize_downvalue(integral[1])
    args = residual[1:] if at(residual, 'Multiply') else (residual,)
    # A linear and a quadratic radicand, each under its own root.
    roots = [arg for arg in args if at(arg, 'Power') and arg[2] == Fraction(-1, 2)]
    assert len(roots) == 2
    radicands = [sp.cancel(polynomial(root[1], {}, u)) for root in roots]
    weight = sp.cancel(polynomial(mul(*(arg for arg in args if arg not in roots)), {}, u))
    return radicands, weight, guard, phase, chart


@lru_cache(maxsize=512)
def reciprocal_cubic(cubic, u, center, boundary, residual, real):
    F, B = (sp.lambdify(u, p, 'mpmath') for p in (cubic, boundary))
    if real and any(sp.im(z) != 0 for z in sp.roots(cubic)):
        b, moments = conjugate_moments(cubic, u, center, residual)
        center = numeric(center)
        return lambda _: lambda v: B(v)*mp.sqrt(F(v)) + moments(mp.sqrt((v-center)/b))

    lower, other = split_order(sp.roots(cubic), center)
    modulus = numeric((lower-center)/(other-center))
    b, center = numeric(lower-center), numeric(center)
    h0, h1, h2 = (numeric(residual.nth(i)) for i in (1, 2, 0))
    def based(anchor):
        z0 = mp.sqrt((anchor-center)/b)
        scale = mp.sqrt(F(anchor))/(z0*mp.sqrt(1-z0*z0)*mp.sqrt(1-modulus*z0*z0))

        def primitive(v):
            z = z0*mp.sqrt((v-center)/(anchor-center))
            return B(v)*mp.sqrt(F(v)) + 2*b/scale*split_moments(h0, h1, h2, center, b, modulus, z)

        return primitive

    return based


def named_witnesses(ids):
    uri = CORPUS.resolve().as_uri() + '?mode=ro'
    params = ','.join('?' for _ in ids)
    with sqlite3.connect(uri, uri=True) as db:
        rows = db.execute(f"""select global_integral_number, command_in_rubi from main
            where global_integral_number in ({params}) and rubi_grade like 'F%'""", ids)
        for i, cmd in rows:
            if int.from_bytes(sha256(re.sub(r'\d+', '#', cmd).encode()).digest(), 'big') % 4 == 0:
                raise ValueError(f'{i}: not a work input')
            tree = term(cmd)
            if tree[0] != 'Int' or tree[2] != 'x':
                raise ValueError(f'{i}: unexpected integrand')
            yield i, tree[1]


def failed_inputs(*, holdout=False):
    """Use the frozen hash split; never read answer columns."""
    uri = CORPUS.resolve().as_uri() + '?mode=ro'
    with sqlite3.connect(uri, uri=True) as db:
        for i, cmd in db.execute("""select global_integral_number, command_in_rubi from main
            where (output_folder like '%/121_1.2.2.7' or output_folder like '%/122_1.2.2.8')
              and rubi_grade like 'F%' order by global_integral_number"""):
            bucket = int.from_bytes(sha256(re.sub(r'\d+', '#', cmd).encode()).digest(), 'big') % 4
            if (bucket == 0) == holdout:
                yield i, term(cmd)[1]


def work_inputs():
    return failed_inputs()


def input_shape(body):
    """A conservative structural candidate, not a rule applicability claim."""
    x = sp.Dummy('x')
    orders, polys, degree, m = {}, {}, 0, 0
    try:
        for base, order in factors(body):
            if base == 'x' and order % 2 == 0:
                m += int(order/2)
                continue
            g = sp.Poly(polynomial(base, {}, x), x)
            if any(i % 2 for (i,), _ in g.terms()):
                return None
            deg = g.degree() // 2
            if order == 1:
                degree += deg
            elif deg in (1, 2) and deg not in orders:
                orders[deg] = order
                polys[deg] = g.as_expr()
            else:
                return None
    except (TypeError, ValueError, KeyError, sp.PolynomialError):
        return None
    if degree > 3 or m < -7 or set(orders) != {1, 2}:
        return None
    q, p = orders[1], orders[2]
    if p == -2 and q == 'q':
        return {'family': 'symbolic'}
    if isinstance(q, Fraction) and q.denominator == 2:
        if p == -2:
            return {'family': 'conic'}
        if isinstance(p, Fraction) and p.denominator == 2:
            curve = sp.Poly(x*x*polys[1]*polys[2], x)
            # All source factors are even. Their gcd with the derivative
            # always contains x; any extra degree is a singular t-curve.
            return {'family': 'elliptic', 'squarefree_in_t': sp.gcd(curve, curve.diff()).degree() == 1}
    return None


def released_inputs():
    uri = CORPUS.resolve().as_uri() + '?mode=ro'
    with sqlite3.connect(uri, uri=True) as db:
        for i, cmd in db.execute("""select global_integral_number, command_in_rubi from main
            where (output_folder like '%/121_1.2.2.7' or output_folder like '%/122_1.2.2.8')
              and rubi_grade like 'A%' order by global_integral_number"""):
            tree = term(cmd)
            if tree[0] == 'Int' and tree[2] == 'x':
                yield i, tree[1]


def released_shape_candidates():
    """Identify literal released successes worth auditing after rule dispatch."""
    for i, body in released_inputs():
        if kind := input_shape(body):
            print(json.dumps({'id': i, 'released_shape_candidate': kind}))


def overlap_audit():
    """Test direct extension matches and list released degeneracies by ID.

    This does not model what earlier released rules do after expansion or
    distribution of the polynomial. In particular, a literal match with a
    residual integral is not a competing solve.
    """
    comparable = [r for r in read_rules() if r.path.name in {'1.1.2.5.m', '1.1.2.6.m', '1.2.2.3.m', '1.2.2.4.m'}]
    local = [r for r in read_rules() if r.path.name in {'1.2.2.7.m', '1.2.2.8.m'}]
    params = dict(A=2, B=3, C=5, D=7, a=4, b=-5, c=1, d=3, e=2, q=Fraction(2, 7))
    for case, body in released_inputs():
        kind = input_shape(body)
        if kind is None:
            continue
        with mp.workdps(65):
            t = sp.Symbol('t')
            for fixture in (params, params | {'c': -1}):
                for rule_id, _ in written_matches(local, body, fixture):
                    data = normalize(body, fixture, t)
                    family = kind['family']
                    if family == 'conic':
                        report = conic_probe(body, fixture)
                    elif family == 'symbolic':
                        report = symbolic_probe(body, data, fixture, t)
                    else:
                        report = reciprocal_probe(body, data, fixture, t)
                    assert report['written_rule'] == rule_id
                    print(json.dumps({'id': case, 'released_overlap': report}))
                    break
                else:
                    continue
                break
            else:
                print(json.dumps({'id': case, 'released_shape_candidate': kind, 'direct_written_matches': []}))
    for case, body in work_inputs():
        for c in (1, -1):
            for rule in comparable:
                try:
                    for rule_id, result in written_matches((rule,), body, params | {'c': c}):
                        print(json.dumps({'id': case, 'direct_match': rule_id,
                                          'emits_int': contains_head(result, 'Int'), 'c': c}))
                except ValueError as err:
                    print(json.dumps({'id': case, 'unresolved_match': rule.id, 'reason': str(err)}))


def contains_head(node, head):
    return isinstance(node, tuple) and (node[0] == head or any(contains_head(z, head) for z in node[1:]))


def work_probes():
    cases = list(work_inputs())
    if len(cases) != 146:
        raise ValueError(f'expected 146 work inputs, found {len(cases)}')
    t = sp.Symbol('t')
    with mp.workdps(65):
        q = mp.mpf(2)/7
        points = (mp.mpf('-.25'), mp.mpf('.2'), mp.mpc('.31', '.11'))
        for i, body in cases:
            params = dict(A=2, B=3, C=5, D=7, d=3, e=1, a=4, b=-5, c=1)
            data = normalize(body, params, t)
            if data['T'] == 4+t*t:
                params['c'] = -1  # Choose the split fixture for the printed pure plus form.
                data = normalize(body, params, t)
            kind = 'symbolic' if data['D_order'] == 'q' else 'conic' if data['T_order'] == -2 else 'elliptic'
            for x in points:
                if kind == 'symbolic':
                    f = symbolic(data, t, q)
                elif kind == 'conic':
                    f = conic(data, t, x, real=not x.imag)
                else:
                    f, _, _ = split_witness(data, t, x)
                try:
                    check(body, params | {'q': q}, f, x, direction=1+1j if x.imag else 1)
                except AssertionError as err:
                    raise AssertionError(f'{i}: {err}') from err
            print(json.dumps({'id': i, 'fixture': kind, 'derivative_probes': len(points)}))


def written_rules(suffixes):
    prefix = 'rubiExtension01_02_02_07'
    rules = [r for r in read_rules() if r.name.removeprefix(prefix) in suffixes]
    if len(rules) != len(suffixes):
        raise AssertionError(f'missing written rules: {suffixes}')
    return rules


def exact_square_root(value):
    if isinstance(value, (int, Fraction)) and value >= 0:
        value = Fraction(value)
        n, d = isqrt(value.numerator), isqrt(value.denominator)
        if n*n == value.numerator and d*d == value.denominator:
            return Fraction(n, d)
    return 'Sqrt', value


def written_matches(rules, body, params):
    source = normalize_downvalue(eval_term(freeze(body), params))
    for rule in rules:
        pattern = eval_term(freeze(rule.pattern[1]), {})
        envs = (env for env in match(pattern, source, {'x': 'x'}) if eval_term(freeze(rule.guards), env))
        # Flat matching can bind optional coefficients to grouped terms.
        # The written FreeQ guard must reject any such binding involving x.
        for env in envs:
            yield rule.id, eval_term(freeze(rule.result), env | {'Sqrt': exact_square_root})


FIXTURE = dict(A=2, B=3, C=5, D=7, a=4, b=-5, c=1, d=3, e=1)


@lru_cache(maxsize=1)
def all_local_rules():
    return tuple(r for r in read_rules() if r.path.name in {'1.2.2.7.m', '1.2.2.8.m'})


def reciprocal_probe(body, data, fixture, t, *, conjugate=False):
    rules = tuple(r for r in all_local_rules() if r.name.endswith('Reciprocal'))
    [(rule_id, result)] = written_matches(rules, body, fixture)
    u = sp.Symbol('u')
    center = 1/data['D'].subs(t, 0)
    radicands, weight, guard, phase, chart = written_cubic_residual(result, u)
    v, cubic, reference_weight = elliptic_weight(data, t)
    cubic = cubic.subs(v, u)
    # The product of the two roots is e^2 times the root of the cubic, up to a locally constant sign.
    scale = data['D'].diff(t)**2
    assert sp.cancel(scale**2*cubic-sp.prod(radicands)) == 0
    weight = sp.cancel(weight/scale)
    assert sp.cancel(reference_weight.subs(v, u)-weight) == 0
    roots = [sp.lambdify(u, r, 'mpmath') for r in (*radicands, cubic)]
    reduced = hermite(weight, cubic, u)
    points = (mp.mpf('-.25'), mp.mpf('.2'), mp.mpc('.31', '.11'), mp.mpc('-.22', '-.08'))
    for x in points:
        anchor = evaluate(chart, {'x': x})
        primitive = reciprocal_cubic(cubic, u, center, *reduced[:2], not x.imag)(anchor)
        left, right, joint = (mp.sqrt(r(anchor)) for r in roots)
        sheets = numeric(scale)*joint/(left*right)

        def composed(z):
            env = {'x': z}
            if not evaluate(guard, env):
                raise WrittenConditionExcluded(guard)
            return sheets*evaluate(phase, env)*primitive(evaluate(chart, env))

        composed(x)
        check(body, fixture, composed, x, 1+1j if x.imag else 1)
    n = len(points)
    if data['m'] >= 0:
        f, _, _ = conjugate_witness(data, t) if conjugate else split_witness(data, t, mp.mpf(0))
        check(body, fixture, f, mp.mpf(0))
        n += 1
    return {'family': 'elliptic', 'written_rule': rule_id, 'derivative_probes': n,
            'nonbranch_residue': bool(reduced[1].nth(0)), 'corrections': reduced[2]}


def symbolic_probe(body, data, fixture, t):
    from rubi_extension_quartic import VARIANTS

    rules = tuple(r for r in all_local_rules() if r.name.removeprefix('rubiExtension01_02_02_07') in VARIANTS)
    pure = not data['T'].coeff(t)
    variant = ('Pure' if pure else '') + ('LinearSymbolic' if sp.degree(data['P'], t) == 1 else 'WeightedSymbolic')
    fixture = fixture | {'q': Fraction(2, 7)}
    points = (mp.mpf('-.2'), mp.mpf(0), mp.mpf('.25'), mp.mpc('.25', '.1'), mp.mpc('-.2', '-.1'))
    fixtures = ((fixture, points), (fixture | {'c': -fixture['c'] if pure else 3}, (mp.mpc('.2', '-.1'),)))
    for local, probes in fixtures:
        [(rule_id, result)] = written_matches(rules, body, local)
        assert rule_id.endswith('07' + variant), rule_id
        for x in probes:
            evaluate(result, {'x': x})  # Check the center even if the stencil omits it.
            check(body, local, lambda v: evaluate(result, {'x': v}), x, 1+1j if x.imag else 1)
    for q in (0, Fraction(5, 2)):
        assert not list(written_matches(rules, body, fixture | {'q': q})), q
    [(_, result)] = written_matches(rules, body, fixture)
    try:
        evaluate(result, {'x': mp.mpf(3)})
    except WrittenConditionExcluded:
        pass
    else:
        raise AssertionError('evaluated through a written Appell cut')
    return {'family': 'symbolic', 'written_rule': rule_id, 'derivative_probes': 6}


def conic_probe(body, fixture):
    rules = tuple(r for r in all_local_rules() if r.name.endswith(('WeightedConic', 'WeightedConicPure')))
    [(rule_id, result)] = written_matches(rules, body, fixture)
    substitution, (integral, residual, binder), variable, chart = result
    assert substitution == 'Subst' and integral == 'Int' and binder == variable == 'x'
    z = sp.Symbol('z')
    R = sp.cancel(polynomial(residual, {}, z))
    chart_at = lambda x: evaluate(chart, {'x': x})
    probes = (mp.mpf('-.2'), mp.mpf(0), mp.mpf('.25'), mp.mpc('.25', '.1'), mp.mpc('-.2', '-.1'))
    for x in probes:
        primitive = rational_primitive(R, z, chart_at(x), real=not x.imag)
        check(body, fixture, lambda v: primitive(chart_at(v)), x, 1+1j if x.imag else 1)
    return {'family': 'conic', 'written_rule': rule_id, 'derivative_probes': len(probes)}


def replay_inputs(cases, *, wanted=None, holdout=False):
    """Dispatch the written rules and replay the receiving terminal."""
    from collections import Counter

    counts = Counter()
    t = sp.Symbol('t')
    with mp.workdps(65):
        for case, body in cases:
            try:
                data = normalize(body, FIXTURE, t)
                q, p = data['D_order'], data['T_order']
                family = 'symbolic' if q == 'q' else 'conic' if p == -2 else 'elliptic'
                if wanted is not None and wanted != family:
                    continue
                fixture = FIXTURE | ({'c': -1} if data['T'] == 4+t*t else {})
                if family == 'symbolic':
                    report = symbolic_probe(body, normalize(body, fixture, t), fixture, t)
                elif family == 'conic':
                    report = conic_probe(body, fixture)
                else:
                    report = reciprocal_probe(body, normalize(body, fixture, t), fixture, t)
            except (NotImplementedError, ValueError, KeyError, TypeError) as error:
                if not holdout:
                    raise AssertionError(f'{case}: {error}') from error
                report = {'family': 'open', 'reason': str(error)}
            counts[report['family']] += 1
            print(json.dumps({'id': case, **report}))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay-holdout', action='store_true', help='replay the frozen holdout without changing rules')
    parser.add_argument('--replay-work', action='store_true', help='replay the complete work partition')
    parser.add_argument('--written-conic', action='store_true', help='replay the two written conic rules')
    parser.add_argument('--written-reciprocal', action='store_true', help='replay the written reciprocal handoffs')
    parser.add_argument('--written-symbolic', action='store_true', help='replay the four written Appell rules')
    parser.add_argument('--overlap-audit', action='store_true', help='replay direct extension matches on work and released inputs')
    parser.add_argument('--work-probes', action='store_true', help='run specialized probes on the work partition only')
    parser.add_argument('--released-shape-candidates', action='store_true',
                        help='inventory already solved inputs of the same literal source shape')
    args = parser.parse_args()
    if args.replay_holdout:
        counts = replay_inputs(failed_inputs(holdout=True), holdout=True)
        assert sum(counts.values()) == 21, counts
        return
    if args.replay_work or args.written_conic or args.written_reciprocal or args.written_symbolic:
        expected = {'conic': 10, 'elliptic': 132, 'symbolic': 4}
        wanted = ('conic' if args.written_conic else 'elliptic' if args.written_reciprocal else
                  'symbolic' if args.written_symbolic else None)
        actual = replay_inputs(work_inputs(), wanted=wanted)
        assert actual == (expected if wanted is None else {wanted: expected[wanted]}), actual
        return
    if args.overlap_audit:
        overlap_audit()
        return
    if args.work_probes:
        work_probes()
        return
    if args.released_shape_candidates:
        released_shape_candidates()
        return
    work = dict(named_witnesses([39361, 39460, 39596, 39604, 39725]))
    t = sp.Symbol('t')
    params = dict(A=2, B=3, C=5, d=3, e=1, a=1, b=0, c=-1)
    with mp.workdps(65):
        for n, points in ((39361, ('-.2', '0', '.25')), (39604, ('-.2', '0', '.25'))):
            body = work[n]
            data = normalize(body, params, t)
            for x in [*map(mp.mpf, points), mp.mpc('.25', '.1'), mp.mpc('-.2', '-.1')]:
                f = (conic(data, t, x, real=not x.imag) if n == 39361 else
                     symbolic(data, t, mp.mpf(2)/7))
                check(body, params | {'q': mp.mpf(2)/7}, f, x, direction=1+1j if x.imag else 1)
            print(f'{n}: five derivative probes passed')
        irreducible = params | {'c': 1}
        a = normalize(work[39604], irreducible, t)
        q = mp.mpf(2)/7
        check(work[39604], irreducible | {'q': q}, symbolic(a, t, q), mp.mpc('.2', '-.1'), 1+1j)
        print('39604: complex irreducible quartic-factor probe passed')
        for i in (39596, 39725):
            body = work[i]
            fixture = FIXTURE | {'b': 1}
            witness = reciprocal_probe(body, normalize(body, fixture, t), fixture, t, conjugate=True)
            print(json.dumps({'id': i, 'conjugate_fixture': witness}))
        dormant = FIXTURE | {'A': 1, 'B': -2, 'C': 1, 'q': Fraction(2, 7)}
        symbolic_body = freeze(term('Int[(A+B*x^2+C*x^4)*(d+e*x^2)^q/(a+b*x^2+c*x^4)^2,x]')[1])
        rules = [r for r in all_local_rules() if r.name == 'rubiExtension01_02_02_07WeightedSymbolic']
        [(_, result)] = written_matches(rules, symbolic_body, dormant)
        check(symbolic_body, dormant, lambda v: evaluate(result, {'x': v}), mp.mpf('1.2'))
        print('dormant Appell pole: derivative passed beyond the inactive cut')
        repeated = FIXTURE | {'a': 1, 'b': -2, 'c': 1}
        body, = (body for _, body in named_witnesses((39502,)))
        print(json.dumps({'id': 39502, 'repeated_conic_fixture': conic_probe(body, repeated)}))
        for i in (39596, 39460, 39725):
            specialization = params | dict(a=4, b=-5, c=1)
            data = normalize(work[i], specialization, t)
            points = [mp.mpf('-.25'), mp.mpf('.2'), mp.mpc('.31', '.11'), mp.mpc('-.22', '-.08')]
            if i != 39725:
                points.append(mp.mpf(0))
            for x in points:
                f, residue, excess = split_witness(data, t, x)
                check(work[i], specialization, f, x, direction=1+1j if x.imag else 1)
            if i != 39725:
                assert (residue == 0) == (i == 39460), (i, residue)
            else:
                assert excess >= 7, excess
            print(f'{i}: {len(points)} derivative probes, {excess} exact corrections, residue {residue}')


if __name__ == '__main__':
    main()
