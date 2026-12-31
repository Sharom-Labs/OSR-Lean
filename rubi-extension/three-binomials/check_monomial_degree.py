#!/usr/bin/env python3
"""Check the weight produced by the monomial-degree recurrence."""
import mpmath as mp
import sympy as S

from check_formulas import check

x, a, b, c, d, e, f, m, p, q, r = S.symbols('x a b c d e f m p q r')
U, V, W = a+b*x*x, c+d*x*x, e+f*x*x
h, A, B, C = m-5, 2*(p+1), 2*(q+1), 2*(r+1)
k = b*d*f*(m+1+2*(p+q+r))
c0 = h*a*c*e
c1 = (h+A)*b*c*e+(h+B)*a*d*e+(h+C)*a*c*f
c2 = (h+A+B)*b*d*e+(h+A+C)*b*c*f+(h+B+C)*a*d*f
weight = c0+c1*x*x+c2*x**4
boundary_derivative_weight = h*U*V*W+x*x*(A*b*V*W+B*d*U*W+C*f*U*V)
assert S.expand(boundary_derivative_weight-k*x**6-weight) == 0
# Specialize work 12804 to distinct, positive normalized slopes.
assert weight.subs({a: 1, b: 1, c: 1, d: 2, e: 1, f: 3, m: 6,
                    p: -S.S.Half, q: -S.S.Half, r: -S.S.Half}) == 1+12*x**2+33*x**4
print('Monomial-degree recurrence: exact weight and work 12804 residual checked')

# The fourth-moment boundary has weight D4 after removing the common
# reciprocal product of square roots. Its residual has lower powers of x
# and the existing second-kind integrand V/(W*sqrt(U)*sqrt(V)*sqrt(W)).
K4 = 2*b*d*f
D4 = x*x*(b*V+d*U)+e*U*V/W
R4 = e*b*c+(f*(b*c+a*d)+e*b*d)*x*x+e*(a*f-b*e)*V/W
assert S.cancel(f*D4-K4*x**4-R4) == 0


def chart(t):
    U1, V1, W1 = (1+s*t*t for s in (1, 2, 3))
    Y1 = mp.sqrt(U1)*mp.sqrt(V1)*mp.sqrt(W1)
    phi = mp.asin(mp.sqrt(2)*t/mp.sqrt(W1))
    k = mp.mpf(1)/2
    F, E, Pi = mp.ellipf(phi, k), mp.ellipe(phi, k), mp.ellippi(mp.mpf(3)/2, phi, k)
    J0, J2, L = F/mp.sqrt(2), (Pi-F)/(3*mp.sqrt(2)), E/mp.sqrt(2)
    J4 = t*Y1/(4*W1)-(J0+11*J2+2*L)/12
    J6 = t*Y1/24-(J0+12*J2+33*J4)/24
    return Y1, J4, J6


points = [mp.mpf('-0.6'), mp.mpf('0'), mp.mpf('0.5'), mp.mpc('0.25', '0.2')]
for n, i in ((4, 1), (6, 2)):
    check(f'work 12804 degree {n}', lambda t: chart(t)[i], lambda t: t**n/chart(t)[0], points)
print('Quartic bridge: exact residual and eight derivative comparisons passed')

# The weighted positive-order step spends one power of W to turn work
# 12783 into the two moments just checked: J4 + 3*J6 in this chart.
for t in points:
    check('work 12783 positive-order step', lambda z: chart(z)[1]+3*chart(z)[2],
          lambda z: z**4*(1+3*z*z)/chart(z)[0], [t])

# Work 12339, on the same chart, starts with two unweighted and weighted
# positive-order steps and ends at J0 + 2*J2 + J4.
def work_12339(t):
    h = mp.asin(mp.sqrt(2)*t/mp.sqrt(1+3*t*t))
    F = mp.ellipf(h, mp.mpf(1)/2)
    Pi = mp.ellippi(mp.mpf(3)/2, h, mp.mpf(1)/2)
    return F/mp.sqrt(2) + 2*(Pi-F)/(3*mp.sqrt(2)) + chart(t)[1]

check('work 12339 unweighted positive-order step', work_12339,
      lambda z: (1+z*z)**2/chart(z)[0], points)
print('Positive-order steps: eight derivative comparisons passed')

# Work 12797: the reflected slope binds to -1. The first transfer gives
# J_{-2} + 3*J0. Raising the zero pole gives -Y/x - J2 - 6*J4.
def work_12797(t):
    U1, V1, W1 = (1+s*t*t for s in (-1, 1, 3))
    Y1 = mp.sqrt(U1)*mp.sqrt(V1)*mp.sqrt(W1)
    h = mp.asin(2*t/mp.sqrt(W1))
    k = mp.mpf(1)/2
    F, E, Pi = mp.ellipf(h, k), mp.ellipe(h, k), mp.ellippi(mp.mpf(3)/4, h, k)
    J0, J2, L = F/2, (Pi-F)/6, E/2
    J4 = -t*Y1/(2*W1)-(J0+J2)/6+2*L/3
    return -Y1/t-J2-6*J4+3*J0

check('work 12797 reflected slope and zero pole', work_12797,
      lambda z: mp.sqrt(1+3*z*z)/(z*z*mp.sqrt(1-z*z)*mp.sqrt(1+z*z)),
      [z for z in points if z != 0])
print('Reflected-slope zero-pole branch: three derivative comparisons passed')
