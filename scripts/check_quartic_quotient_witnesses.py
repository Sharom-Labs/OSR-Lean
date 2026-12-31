#!/usr/bin/env python3
"""Derivative probes for the signed quartic quotient paths (no stored answers)."""
from fractions import Fraction
from math import comb, prod
from hashlib import sha256
import re
import sqlite3

import mpmath as mp
import sympy as sp

from check_lambert_w_extension import CORPUS, evaluate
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
        if head == 'Multiply':
            for a in args:
                yield from factors(a, mult)
            return
        if head == 'Power':
            if args[1] == 'q' and mult == 1:
                yield args[0], 'q'
            else:
                yield from factors(args[0], mult * number(args[1]))
            return
        if head == 'Sqrt':
            yield from factors(args[0], mult / 2)
            return
    yield node, mult


def polynomial(node, env, x):
    if isinstance(node, int):
        return sp.Integer(node)
    if isinstance(node, str):
        return x if node == 'x' else sp.sympify(env[node])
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
        shift = t + r
        a = sp.Poly(proper.as_expr().subs(t, shift), t, domain=field)
        b = sp.Poly(d.as_expr().subs(t, shift), t, domain=field).exquo(sp.Poly(t**multiplicity, t))
        c = []
        for i in range(multiplicity):
            c.append(sp.simplify((a.nth(i) - sum(b.nth(i-j)*v for j, v in enumerate(c))) / b.nth(0)))
        terms.extend((r, multiplicity-i, v) for i, v in enumerate(c) if v)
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
    poly, terms = partial_fractions(weight, u)
    boundary, residual = 0, poly.as_expr()
    slope = cubic.diff(u)
    for r, order, value in terms:
        residual += value/(u-r)**order
    excess = 0
    for r in dict.fromkeys(r for r, _, _ in terms):
        branch = cubic.subs(u, r) == 0
        tip = slope.subs(u, r) if branch else cubic.subs(u, r)
        if tip == 0:
            raise ValueError('singular cubic')
        for n in range(max(order for pole, order, _ in terms if pole == r), 0 if branch else 1, -1):
            _, current = partial_fractions(residual, u)
            value = next((a for pole, order, a in current if pole == r and order == n), 0)
            if not value:
                continue
            k = n if branch else n-1
            scale = (sp.Rational(1, 2)-k)*tip if branch else -k*tip
            step = value/scale/(u-r)**k
            boundary += step
            residual = sp.cancel(residual - cubic*step.diff(u) - slope*step/2)
            excess += 1
    while (poly := partial_fractions(residual, u)[0]).degree() >= 2:
        n = int(poly.degree())-2
        step = poly.LC()*u**n/((n+sp.Rational(3, 2))*sp.Poly(cubic, u).LC())
        boundary += step
        residual = sp.cancel(residual - cubic*step.diff(u) - slope*step/2)
        excess += 1
    remainder = sp.Poly(sp.cancel(u*residual), u)
    if remainder.degree() > 2:
        raise AssertionError('unreduced cubic weight')
    if sp.cancel(weight-cubic*sp.diff(boundary, u)-slope*boundary/2-residual) != 0:
        raise AssertionError('invalid exact Hermite decomposition')
    return boundary, remainder, excess


def split_witness(data, t, at):
    """Local Legendre check on a split specialization, based at the old center.

    This is a derivative witness, not dispatch or a general cubic terminal.
    The sine argument is formed with x itself, not sqrt(x*x).
    """
    u, cubic, weight = elliptic_weight(data, t)
    boundary, residual, steps = hermite(weight, cubic, u)
    D, T = data['D'], data['T']
    d, e = D.subs(t, 0), D.diff(t)
    center = 1/d
    roots = [r for r, n in sp.roots(cubic).items() if r != center and n == 1]
    lower = max(r for r in roots if r < center)
    other, = set(roots) - {lower}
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
        phi = mp.asin(z)
        F, E = mp.ellipf(phi, modulus), mp.ellipe(phi, modulus)
        moments = (h0+h1*c0)*F
        if h1:
            moments += h1*b*(F-E)/modulus
        if h2:
            moments += h2/c0*mp.ellippi(-b/c0, phi, modulus)
        boundary_value = stepfn(1/lin)*(x*mp.sqrt(lin)*mp.sqrt(tfn(x*x))/lin**2)
        return boundary_value + (2*b/sheet_scale)*moments

    return primitive, residual.nth(0), steps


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


def main():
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
