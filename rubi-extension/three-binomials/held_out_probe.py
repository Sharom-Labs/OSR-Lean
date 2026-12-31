#!/usr/bin/env python3
"""One-pass numerical probe; run from the repository root with input and output paths.

This checks formula components after specializing the source. It does not
execute the written Rubi rules, prove dispatch coverage, or use stored answers.
The output must not exist, to avoid overwriting an earlier receipt.
"""
import collections
import json
import math
import signal
import sys
from pathlib import Path

import mpmath as mp
import sympy as sp
from sympy.parsing.mathematica import parse_mathematica

sys.path.insert(0, str(Path.cwd() / 'rubi-extension/three-binomials'))
import check_formulas as g

u, x = g.u, sp.Symbol('x')
mp.mp.dps = 55
anchor = mp.mpc('0.38', '0.12')
nearby = anchor + mp.mpc('0.007', '-0.011')


def as_even(base):
    terms = sp.Poly(base, x).terms()
    if any(i % 2 for (i,), c in terms):
        return None
    return sum(c*u**(i//2) for (i,), c in terms)


def factors(term):
    m, L, p = sp.S.Zero, [], []
    for f in sp.Mul.make_args(term):
        b, e = f.as_base_exp()
        if not b.has(x):
            continue
        if b == x:
            m += e
        else:
            b = as_even(b)
            if b is None or not isinstance(e, sp.Rational) or (2*e).q != 1:
                raise ValueError('unrecognized source factor')
            L.append(b)
            p.append(e)
    return m, L, p


def roots_of(P):
    _, fs = sp.factor_list(P, u)
    roots = []
    for f, n in fs:
        if n != 1 or sp.degree(f, u) != 1:
            raise ValueError('nonlinear reduced branch factor')
        a, b = sp.Poly(f, u).all_coeffs()
        roots.append(-b/a)
    return roots


def close(a, b):
    if not (mp.isfinite(a) and mp.isfinite(b) and abs(a-b) <= mp.mpf('2e-31') * max(1,abs(b))):
        raise ArithmeticError('derivative discrepancy')


def local_rational(R, v0, secant=False):
    # Independently test the B4 differential through its rational chart.
    # The generic conic case is a chart check; its rational derivative
    # is integrated numerically here, not reported as a written terminal.
    f = g.fn(R)
    if secant:
        return lambda v: (v-v0)*mp.quad(lambda w: f(v0+w*(v-v0)), [0,1])
    return g.rational(R, v0, False)


def pipeline(term):
    m, L, p = factors(term)
    source0 = sp.lambdify(x, term, 'mpmath')
    if not isinstance(m, sp.Rational):
        raise ValueError('unrecognized monomial order')
    if m.q != 1:
        if any(e.q != 1 for e in p):
            raise ValueError('fractional monomial with radical')
        d = int(m.q)
        R = sp.cancel(d*u**(d*m+d-1)*math.prod(f.subs(g.u, u**(2*d))**e for f,e in zip(L,p)))
        v = lambda x: mp.root(x,d)
        A = local_rational(R, v(anchor), secant=True)
        normalized = lambda x: g.fn(R)(v(x))/(d*v(x)**(d-1))
        return 'B5 rational-order chart', lambda x: A(v(x)), source0, normalized
    R, P, Y, normalized = g.normalizer(int(m), p, L, anchor)
    n = sp.degree(P, u)
    if n == 0:
        A = local_rational(R, anchor*anchor)
        return 'B4 rational terminal', lambda x: A(x*x)/Y(anchor), source0, normalized
    if n <= 2:
        a = anchor*anchor+mp.mpc('0.03', '0.01')
        y = Y(mp.sqrt(a))
        p1 = g.fn(sp.diff(P,u))(a)
        p2 = g.num(sp.Poly(P,u).nth(2))
        T = lambda v: a+(p1-2*y*v)/(v*v-p2)
        Rf = g.fn(R)
        v = lambda x: (Y(x)-y)/(x*x-a)
        v0 = v(anchor)
        close(T(v0), anchor*anchor)
        r = lambda v: -2*Rf(T(v))/(v*v-p2)
        A = lambda w: (w-v0)*mp.quad(lambda s: r(v0+s*(w-v0)), [0,1])
        return 'B4 conic chart', lambda x: A(v(x)), source0, normalized
    if n not in (3,4):
        raise ValueError('radical degree outside elliptic target')
    roots = sorted(roots_of(P))
    if n == 3:
        a,b,c = roots
        d = b-a
        k = d/(c-a)
        A,B,C,D = d,a,0,1
    else:
        s, *remaining = roots
        a,b,c = sorted(1/(r-s) for r in remaining)
        d = b-a
        k = d/(c-a)
        A,B,C,D = s*d,s*a+1,d,a
    RR,Q = g.mobius(R,P,A,B,C,D)
    assert u not in sp.cancel(Q/(u*(1-u)*(1-k*u))).free_symbols
    v = lambda x: (g.num(D)*x*x-g.num(B))/(g.num(A)-g.num(C)*x*x)
    E,y = g.legendre(RR,k,v(anchor))
    scale = (g.num(C)*v(anchor)+g.num(D))**2*Y(anchor)/y(v(anchor))
    return 'B3 elliptic terminal', lambda x: E(v(x))/scale, source0, normalized


def check(entry):
    # Never read the reference antiderivative. Specialize free constants
    # once, without choosing values using the stored result.
    f = parse_mathematica(entry['integrand'])
    syms = sorted(f.free_symbols-{x}, key=str)
    subs = {s: sp.Rational(1,2) if str(s) in {'m','n'} else sp.prime(i+2) for i,s in enumerate(syms)}
    f = f.subs(subs)
    # Normalize bare unit magnitudes and individual terms only; avoid
    # expanding rational powers across distinct principal bases.
    f = sp.expand_mul(f)
    results = []
    for t in sp.Add.make_args(f):
        label, F, raw, normalized = pipeline(t)
        diff = lambda z: mp.diff(F,z,direction=mp.mpc(2,1))
        raw0, norm0 = raw(anchor), normalized(anchor)
        if not norm0:
            raise ArithmeticError('vanishing normalized source at anchor')
        scale = raw0/norm0
        close(diff(anchor), norm0)
        close(diff(nearby)*scale, raw(nearby))
        results.append(label)
    return tuple(sorted(set(results)))


def timed_out(*_):
    raise TimeoutError('per-row bound')

signal.signal(signal.SIGALRM,timed_out)
infile = Path(sys.argv[1])
outfile = Path(sys.argv[2])
# Exclusive creation prevents accidental re-use of the held-out set by this run.
with outfile.open('x') as out:
    rows = json.loads(infile.read_text())
    counts = collections.Counter()
    for row in rows:
        signal.alarm(14)
        try:
            result = check(row)
            counts.update(['successful rows', *result])
            details = {'id': row['id'], 'checks': result}
        except Exception as exc:
            reason = f'{type(exc).__name__}: {str(exc)[:160]}'
            counts.update(['unverified rows', reason])
            details = {'id': row['id'], 'unverified': reason}
        finally:
            signal.alarm(0)
        out.write(json.dumps(details)+'\n')
        out.flush()
    out.write(json.dumps({'total':len(rows), 'counts':dict(counts)})+'\n')
    print(json.dumps({'total':len(rows), 'counts':dict(counts)},indent=2))
