"""Differentiate the written quartic and inverse-square steps on the positive chart."""

import mpmath as mp

mp.mp.dps = 65


def check(factors, points):
    a, b, c, d, e, f = map(mp.mpf, factors)
    alpha, beta, gamma = b/a, d/c, f/e
    gap = gamma-alpha
    assert gap > 0 and a*c*e > 0
    scale = mp.sqrt(gap*a*c*e)
    k, n = (gamma-beta)/gap, gamma/gap
    k4 = 2*b*d*f
    assert k4 and gamma

    def chart(x):
        U, V, W = a+b*x*x, c+d*x*x, e+f*x*x
        assert min(U, V, W) > 0
        phi = mp.asin(mp.sqrt(gap)*x/mp.sqrt(1+gamma*x*x))
        F = mp.ellipf(phi, k)/scale
        E = (c/e)*mp.ellipe(phi, k)/scale
        P = (mp.ellippi(n, phi, k)/scale-F)/gamma
        Y = mp.sqrt(U*V*W)
        Q = (f*x*Y/W - e*b*c*F - (f*(b*c+a*d)+e*b*d)*P - e*(a*f-b*e)*E)/k4
        return Y, F, P, Q

    def inverse_square(x):
        Y, _, P, Q = chart(x)
        return (-Y/x + (b*d*e+b*c*f+a*d*f)*P + 2*b*d*f*Q)/(a*c*e)

    # For (-3/2, +1/2, -1/2), raise the U order and then transfer
    # the extra V factor. The children are linear combinations of J0..J6.
    A, B, C = -mp.mpf('0.5'), mp.mpf('1.5'), mp.mpf('0.5')
    delta, gamma_det = b*c-a*d, b*e-a*f
    K = -2*a*A*delta*gamma_det
    ell = 1+2*A
    R0 = ell*b*b*c*e-2*a*A*(d*gamma_det+f*delta+d*f*a)
    R1 = ell*b*b*(c*f+d*e)-2*a*A*d*f*b+2*b*b*(d*B*e+f*C*c)
    R2 = b*b*d*f*(ell+2*(B+C))

    def mixed_orders(x):
        Y, F, P, Q = chart(x)
        J6 = (x*Y - a*c*e*F - 2*(b*c*e+a*d*e+a*c*f)*P
              - 3*(b*d*e+b*c*f+a*d*f)*Q)/(4*b*d*f)
        U, V = a+b*x*x, c+d*x*x
        return (b*b*x*Y*V/U - R0*(c*F+d*P) - R1*(c*P+d*Q) - R2*(c*Q+d*J6))/K

    for x in map(mp.mpf, points):
        Y, _, _, _ = chart(x)
        assert abs(mp.diff(lambda t: chart(t)[3], x) - x**4/Y) < mp.mpf('1e-55')
        assert abs(mp.diff(mixed_orders, x) - (c+d*x*x)/((a+b*x*x)*Y)) < mp.mpf('1e-55')
        if x:
            assert abs(mp.diff(inverse_square, x) - 1/(x*x*Y)) < mp.mpf('1e-55')


check((1, 1, 2, 3, 3, 9), ('-1.25', '0', '0.7'))
check((1, -2, 2, -1, 3, 6), ('-0.68', '0', '0.45'))
print('Positive intercepts: quartic, inverse-square, and mixed half-order derivatives checked')
