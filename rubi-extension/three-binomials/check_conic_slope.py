#!/usr/bin/env python3
"""Check the Euler slope chart with a negative intercept."""
import mpmath as mp
import sympy as sp

mp.mp.dps = 50

y = sp.Symbol('y')
beta = sp.sqrt(2)
back = (y + 1/y)/(2*beta)
residual = 1/(beta*y*(-1+2*back**2))
primitive = -(y*y+1)/(beta*(y*y-1))
assert sp.cancel(residual - sp.diff(primitive, y)) == 0


def lifted(x):
    v = mp.sqrt(-1+2*x*x)+mp.sqrt(2)*x
    return -(v*v+1)/(mp.sqrt(2)*(v*v-1))


for x in (mp.mpf('-1'), mp.mpf('1'), mp.mpc('1', '0.2')):
    expected = (-1+2*x*x)**(-mp.mpf('1.5'))
    got = mp.diff(lifted, x, direction=1+1j if x.imag else 1)
    assert abs(got-expected) < mp.mpf('1e-40'), (x, got, expected)
print('Slope chart: one exact rational primitive and three derivative checks passed')
