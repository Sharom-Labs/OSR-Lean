#!/usr/bin/env python3
"""Specializations of the two monomial shifts at a quadratic pole."""
import mpmath as mp
import sympy as sp

from check_formulas import check
from check_rubi_agreement import rubi, term, written_rules

x, a, b, w = sp.symbols('x a b w', nonzero=True)
U = a+b*x**2
assert sp.cancel(x**2*w/U-(w-a*w/U)/b) == 0
assert sp.cancel(x**-2*w/U-(x**-2*w-b*w/U)/a) == 0


# Instantiate the actual written ASTs. Check each binding against the
# preceding residual, including the residual whose monomial disappears.
rules = {name: rubi(src) for name, src in written_rules()
         if name.endswith('WeightAtBinomialPole')}
for name, orders, exp, step, p, slopes in (
    ('LowerWeightAtBinomialPole', (2,), sp.S.Half, -2, -1, (1, -1, 2)),
    ('RaiseWeightAtBinomialPole', (-6, -4, -2), -sp.S.Half, 2, -1, (1, -1, 2)),
    ('LowerWeightAtBinomialPole', (2,), -sp.S.Half, -2, -3*sp.S.Half, (3, -1, 1)),
    ('RaiseWeightAtBinomialPole', (-2,), -sp.S.Half, 2, -3*sp.S.Half, (3, -1, 1)),
):
    rule = rules[name]
    b, d, f = slopes
    bound = dict(a=1, b=b, c=1, d=d, e=1, f=f, x=x)
    U, V, W = (1+s*x*x for s in slopes)
    unweighted = V**exp * W**exp
    residual = x**orders[0] * U**p * unweighted
    for order in orders:
        env = bound | dict(m=order, p=p, q=exp, r=exp)
        for op, l, r in rule['conditions']:
            u, v = term(l, env), term(r, env)
            assert {'ge': u >= v, 'ne': u != v}[op]
        assert term(rule['body'], env) == residual
        (i1, raised), (i2, pole) = ((i, term(body, env)) for i, body in rule['integrals'])
        assert raised == x**(order+min(0,step)) * U**(p+1) * unweighted
        assert pole == x**(order+step) * U**p * unweighted
        assert sp.cancel((term(rule['result'], env | {i1: raised, i2: pole})-residual)/unweighted) == 0
        residual = pole
    assert residual == U**p * unweighted


def kernels(t):
    V, W = 1-t*t, 1+2*t*t
    Y = mp.sqrt(V)*mp.sqrt(W)
    phi = mp.asin(t)
    F, E = mp.ellipf(phi, -2), mp.ellipe(phi, -2)
    K0, K2 = F, (E-F)/2
    K4 = (K0+2*K2-t*Y)/6
    K_2 = -Y/t-2*K2
    K_4 = -Y/(3*t**3)-2*K_2/3+2*K0/3
    K_6 = -Y/(5*t**5)-4*K_4/5+6*K_2/5
    arc = mp.asin(mp.sqrt(3)*t/mp.sqrt(W))
    k, n = mp.mpf(2)/3, mp.mpf(1)/3
    P0 = (2*mp.ellipf(arc, k)-mp.ellippi(n, arc, k))/mp.sqrt(3)
    return Y, K0, K2, K4, K_2, K_4, K_6, P0


def positive(t):
    _, K0, K2, K4, _, _, _, P0 = kernels(t)
    return -2*K0+3*K2-2*K4+2*P0


def negative(t):
    _, _, _, _, K_2, K_4, K_6, P0 = kernels(t)
    return K_6-K_4+K_2-P0


points = [mp.mpf('-0.4'), mp.mpf('0.3'), mp.mpc('0.2', '0.25'), mp.mpc('0.5', '-0.1')]
check('work 12516', positive, lambda z: z*z*kernels(z)[0]/(1+z*z), points)
check('work 12633', negative, lambda z: 1/(z**6*kernels(z)[0]*(1+z*z)), points)
def three_radical(t):
    U1, V1, W1 = (1+s*t*t for s in (-1, 1, 3))
    Y = mp.sqrt(U1)*mp.sqrt(V1)*mp.sqrt(W1)
    phi = mp.asin(2*t/mp.sqrt(W1))
    k = mp.mpf(1)/2
    F, E = mp.ellipf(phi, k), mp.ellipe(phi, k)
    Pi = mp.ellippi(mp.mpf(3)/4, phi, k)
    J0, J2, L = F/2, (Pi-F)/6, E/2
    J4 = -t*Y/(2*W1)-(J0+J2)/6+2*L/3
    return Y, J0, -Y/t-J2-6*J4, (3*L-J0)/2


def positive_half(t):
    _, J0, _, S = three_radical(t)
    return (J0-S)/3


def negative_half(t):
    _, _, Jminus2, S = three_radical(t)
    return Jminus2-3*S


check('work 12814', positive_half, lambda z: z*z/(three_radical(z)[0]*(1+3*z*z)), points)
check('work 12816', negative_half, lambda z: 1/(z*z*three_radical(z)[0]*(1+3*z*z)), points)
print('Binomial-pole monomial shifts: literal specializations and 16 derivative checks passed')
