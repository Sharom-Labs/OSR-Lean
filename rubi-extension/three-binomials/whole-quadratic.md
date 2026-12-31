# A whole-quadratic Hermite step

Let `Q = x^2 + b*x + a`, `S = d + e*x`, and let `Y` be a local
square root of `Q*S`. In the real case take `b^2 < 4*a` and work where
`S > 0`. The input at order `n ≥ 1` is `N/(Q^n*Y)`, with `N`
polynomial. To lower the order, use the following expressions, all in
the variable of the integrand:

```
u = d*b - 2*e*a
v = 2*d - e*b
norm = u^2 - b*u*v + a*v^2
H = PolynomialRemainder[N*(u - b*v - v*x), Q, x]/((1/2 - n)*norm)
W = (N - (1/2 - n)*S*(2*x + b)*H)/Q
R = W - S*D[H,x] - e*H/2
```

The rule result is `H*Y/Q^n + Int[R/(Q^(n-1)*Y), x]`. The
quotient defining `W` is exact; the polynomial can also be written
with `PolynomialQuotient`. Indeed `u+v*x` is the remainder of `S*Q'`
modulo `Q`, and its product with `u-b*v-v*x` is `norm` modulo `Q`.
`quadratic_hermite_certificate` in `CubicHermite.lean` verifies the
remainder construction; `hermite_branch_step` verifies the derivative.

The scalar `1/2 - n` never vanishes at an integer pole order. By
`quadratic_remainder_norm_pos`, `norm` is positive if either remainder
coefficient is nonzero. For a genuine cubic (`e ≠ 0`) they cannot both
vanish: `v=0` would give `2*d=e*b` and hence
`u=e*(b^2-4*a)/2 ≠ 0`. If `S` is constant and nonzero, `v=2*d`
is already nonzero. This computation requires no quadratic roots,
polynomial extended GCD, or division by a coefficient that can vanish
on this stratum. The power of the *whole* `Q` drops by one. At `n=1`
the residual has no finite pole at `Q`.

For example, with `Q=x^2+1`, `S=x+1`, `n=2`, and `N=1`, the rule gives
`H=(x+1)/6` and `R=(x+3)/4`. Thus the derivative of
`(x+1)*Y/(6*Q^2)` is `1/(Q^2*Y) - (x+3)/(4*Q*Y)` on `x>-1`.

The real rational terminal also keeps `Q` whole. In centered form
`Q=(x-c)^2+s^2`, a numerator `A*(x-c)+B` at order `n+1` gives

```
-A/(2*n*Q^n) + B*(x-c)/(2*n*s^2*Q^n)
  + B*(2*n-1)/(2*n*s^2) * Int[1/Q^n, x]
```

for `n ≥ 1`. At order one the primitive is
`A*Log[Q]/2 + (B/s)*ArcTan[(x-c)/s]`. These are the identities in
`RationalTerminal.lean`; they are not new registered rules. In
particular, release section 1.2.1.1 rule 14 already raises the negative
integer power of a bare quadratic without splitting that quadratic
in its residual. Any new rule must leave release-owned cases there.

## Candidate original-variable H1 pattern

For the monic case the coefficient formulas can be written as a Rubi
step, without supplying a new computed procedure. This is a candidate
for the quadratic-factor consumer, not an extension ledger entry:

```mathematica
Int[N_.*(a_+b_.*x_+x_^2)^p_*(d_+e_.*x_)^(-1/2),x_Symbol] :=
  With[{q=a+b*x+x^2,s=d+e*x,u=d*b-2*e*a,v=2*d-e*b},
    With[{h=PolynomialRemainder[N*(u-b*v-v*x),q,x]/
          ((p+1)*(u^2-b*u*v+a*v^2))},
      With[{w=PolynomialQuotient[N-(p+1)*s*(b+2*x)*h,q,x]},
        h*q^(p+1)*Sqrt[s] +
          Int[(w-s*Coefficient[h,x,1]-e*h/2)*q^(p+1)/Sqrt[s],x]]]] /;
  FreeQ[{a,b,d,e,p},x] && PolyQ[N,x] &&
  IntegerQ[p+1/2] && LtQ[p,-1/2] && GtQ[4*a-b^2,0]
```

The indicated guards are for real coefficients. A complex version needs
its own coefficient and principal-domain conditions. On the real regular
source domain, use `Y=Sqrt[q]*Sqrt[s]`, so `p=-n-1/2` and the step above is
exactly the one proved by `hermite_quadratic_branch_step`. Since `h` is
linear, `Coefficient[h,x,1]` is its derivative. The new lemmas
`linear_quadratic_hermite_remainder` and
`real_linear_quadratic_hermite_norm` verify the two coefficient formulas
and nonvanishing without adding another real guard.

For instance, dropping the discriminant test would admit `q=x^2`,
`s=1+x`, `p=-5/2` at `x=1`, where the input is regular but `norm=0`.
Dropping the half-order test would admit `p=-1`, where `p+1=0`.
The order test stops at `p=-1/2`, where the branch pole is already gone.
A constant nonzero `s` needs no additional divisor guard; if a released
conic rule applies, the candidate must follow it.
