# The nondegenerate single conic

Put `D=d+e x²`, `N=q+1/2` and `Y=Sqrt[D]`. Factor the source as
`(f x)^m D^N T^p/Y` before changing the variable, on the source domain.

- Finite real chart: `z=e x/(Y+Sqrt[d])`, `X=2 Sqrt[d] z/(e-z²)` and
  `dz/dx=(e-z²)/(2Y)`. The use of the conjugate slope makes `x=0`
  a regular point of the substitution, not a pole. This chart uses `d>0`.
- Infinity chart: `rho=Sqrt[e]`, `z=Y+rho x`, `X=(z-d/z)/(2 rho)`,
  and `dz/dx=rho z/Y`. Here `z(Y-rho x)=d`. Over the reals `e>0`
  supplies the slope; over the complexes a negative real `e` is also
  allowed because `rho` is constant. The moving square root remains on
  its source domain.

For nonzero `d,e`, `real_chart_cover` shows that `D>0` implies either
`d>0` or `e>0`. Try the finite chart first. For complex coefficients with `d,e != 0`,
`complex_single_conic_normalizes_for` proves applicability on the entire
principal source domain at the written orders. Neither substitution introduces
an exceptional interior point in its chart. With integer `m,p,N` the
residual is rational in `z`, including when its rational poles coalesce;
the rational terminal owns that residual. In particular the order guards
are dispatch conditions, not conditions on the change-of-variable identity:
with `m=1/3`, or `p=1/3`, or `q=1/3` one can leave a cube root (or a
sixth root) of a nonconstant rational function with a zero of order not
compatible with the root, and rational dispatch is no longer valid.

## Witnesses

Use `f=1`, `m=0`, `q=-1/2`, `p=-2` and `T=1+x⁴` in the following
examples. Here `x` denotes the point in the source chart.

| Chart or guard | Example |
|---|---|
| Finite real, all guards | `d=1,e=-1,x=0` gives `z=0` and derivative `-1/2`. |
| Real infinity, all guards | `d=-1,e=1,x=2` gives `z=2+Sqrt[3]` and nonzero derivative. |
| Complex infinity, all guards | `d=1,e=-1,x=0` gives `z=1` with `rho=i` and derivative `i`. |
| Finite real needs positive `d` | With `d=-1,e=1,x=2` the source exists and the anchor root is not real. At `d=0,e=1,x=1`, `z=1` and `e-z²=0`. |
| Finite real needs nonzero `e` | `d=1,e=0,x=0` produces `z=0` and a zero denominator in the residual. |
| Infinity needs nonzero `d` | `d=0,e=1,x=-1` gives `z=0` on a regular source chart. |
| Real infinity needs positive `e` | `d=1,e=-1,x=0` has positive source radicand but no real `rho`. |
| Complex infinity needs nonzero `e` | `d=1,e=0,x=0` gives `rho=0` and a zero denominator in the inverse. |

## Weighted literal biquadratics

The §1.2.2.4 literal rows match `a+c*x^4` without an absent `x²`
term, including negative integer weights. The real and principal complex
coverage theorems `weighted_single_conic_covered_real` and
`weighted_single_conic_covered_complex` apply to either quartic syntax
on the nondegenerate source domain. The replay checks the
first substitution for every nonzero weight in 38130–38144 on the three
charts. For 38134 with `a=d=e=1,c=-1`, the finite-chart residual is

```
8*z²*(1-z²)^5 / ((z²+2z-1)*(z²-2z-1)*(1+z²))²
```

The replay checks its exact partial fractions, leaves `1+z²` whole, and
matches the released elementary rules on the centered terms before
checking the pulled-back derivative. The finite-chart replay also reaches
released elementary terminals for this specialization of all fifteen
orders, including Laurent terms at zero and linear poles at `z=±1`.
The zero weights use §1.2.2.3.

The coefficient witnesses above already have the literal shape. For
`FreeQ`, set `f=1+x²` and `m=2` in a chart with nonzero source:
with `f` held constant the primitive scales by `f²`. Pulling back
that parameter-dependent primitive and differentiating it while letting
`f` vary adds `2*f*f'` times the primitive at unit scale. Thus the
constant-parameter substitution is not a valid rule with a moving `f`.

## Zero intercept in a real half order

When `d=0`, the source domain gives `e>0` and `x!=0`. Put `u=x²`.
The monomial radical is `Sqrt[e]*Abs[x]`, so the chart multiplier is
`x/Abs[x]`; dropping it changes the sign of the derivative on `x<0`.
The residual has denominator `2*Sqrt[e]*u` and its only remaining
powered polynomial is `a+b*u+c*u²`. In particular a half-integral
quartic exponent leaves an ordinary quadratic radical, and an integral
exponent leaves a rational function.

Take `a=c=e=f=1`, `b=d=m=0`, `q=p=1/2`, `x=-1` for a witness. The
residual is `Sqrt[1+u²]/2` and the multiplier is `-1`. Changing `d` to
`1` while keeping the written formula changes the source to
`Sqrt[1+x²]*Sqrt[1+x⁴]` without changing the residual, so `d=0` is
necessary. An odd `m` or a `q` with `q+1/2` nonintegral need not leave
rational weight in `u`: for example `m=1,q=1/2`, or `m=0,q=1/3`.

## Zero intercept on a principal complex chart

Put `u=x²` and retain `x/Sqrt[d+e*x²]` in front of the substituted integral.
For `d=0` its square is `1/e`; the square-root domain gives continuity,
so the factor is locally constant with the original sheet. The denominator
in the residual is `2u`, and there is no separate root of `e` to put on a
cut. The power of `a+b*u+c*u²` is unchanged.

Take `d=0`, `e=-1`, `f=a=1`, `b=c=m=p=0`, `q=-1/2` at `x=i`.
The multiplier is `i`, and the residual is `1/(2u)` at `u=-1`.

- Without `d=0`, take `d=e=f=a=1`, `b=c=m=p=0`, `q=1/2` at `x=1`.
  The proposed result with residual primitive `u/2` has derivative
  `5/(4*Sqrt[2])`, not `Sqrt[2]`. The multiplier is not constant.
- Without integral `m/2`, take `d=0`, `e=f=a=1`, `b=c=p=0`,
  `m=1`, `q=-1/2`, at `x=-1`. The new principal `u^(1/2)` loses
  the minus sign of the original `x`, so the pulled-back derivative
  has the wrong sign.
- Without integral `q+1/2`, take `d=0`, `e=-1`, `f=a=1`, `b=c=m=p=0`,
  `q=-1`, at `x=1`. The source integer power is defined, but the proposed
  principal radical is on its cut.

The literal rows in both sections also match `a+c*x^4` directly. With
`e=-1` and `T=1+x^4`, the unweighted input `Sqrt[-x^2]/T` and the
weighted input `x^2/(Sqrt[-x^2]*T)` leave `-1/(2*(1+u²))` and
`1/(2*(1+u²))`, respectively. In both cases the replay reaches released
§1.1.2.1 #10 and checks the pulled-back derivative on the two opposite
principal charts. The real companion takes `Sqrt[2*x^2]/T` to
`1/(Sqrt[2]*(1+u²))` with multiplier `x/Abs[x]`; the same released
terminal works on both half-axes. The preceding condition witnesses
use only the literal coefficients as well.

## The general quadratic left by the square substitution

For `Q(u)=a+b*u+c*u²`, put `rho=Sqrt[c]`, `z=rho*u+Sqrt[Q(u)]`,
`D(z)=b+2*rho*z`, and `U(z)=(z²-a)/D(z)`. On the source sheet,
`D(z)` cannot vanish when `b²-4*a*c != 0` and `U(z(u))=u`. The
rule matches `r(u)*Q(u)^p` with `RationalFunctionQ[r,u]` and
`IntegerQ[p+1/2]`. Set `R(u)=r(u)*Q(u)^(p+1/2)`; the residual is
`2 R(U(z))/D(z)`. Keeping `p` in the pattern also matches all the old
integer-monomial cases directly, including `r=1`.
`LinearQuadraticConic.monomial_weight` checks the quotient representation
at every point of the old monomial's domain. The checker reads the
rational-function test as a quotient of two polynomial metavariables.
The square root of the leading coefficient is constant; the moving
root stays on the source half-power sheet. In the real unsplit case a
positive source radicand forces `c>0`, so the leading-coefficient chart
is available. The complex chart also allows negative real `c`.

For example, on `x != 0` the zero-intercept rule takes
`x²/(Sqrt[x²]*Sqrt[1+x²+x⁴])` to `x/Abs[x]` times the pullback of
`1/(2*Sqrt[1+u+u²])`. The real conic rule gives the rational residual
`1/(1+2z)`. Thus a primitive is
`(x/Abs[x])/2 * Log[1+2*(x²+Sqrt[1+x²+x⁴])]`. This uses the usual simple
rational pole, not a second rational terminal. The complex rule applies
at `u=1/2` to `Q(u)=1+u-u²`, `m=0`, `p=-1/2`, with `rho=i` and
`D(z)=i*Sqrt[5]`. The same written rule accepts a nonmonomial weight,
for example `r(u)=(1+2*u)/(3+u²)` at `u=1` with `Q(u)=1+3*u+u²`.
For an end-to-end elementary example, `1/(u*Sqrt[-1+3*u+u²])` at
`u=1` leaves `2/(z²+1)`, by exact cancellation. The released arctangent
rule in §1.1.2.1 #10 integrates it on both charts.

- Without the discriminant guard take `Q=u²` at `u=-1`: the source is
  regular for `p=-1/2`, but `z=0` and `D(z)=0`.
- Without the real leading-sign guard, the complex example has a regular
  real source but no real `rho`.
- Without the rational-weight guard, use `Q=1+u+u²`, `r(u)=u^(1/3)`,
  `p=-1/2`, at `u=1`.
  `U(z)` has a simple zero at `z=1`, so the residual is not rational.
- Without integral `p+1/2`, use the same `Q` with `r=1`, `p=0` at `u=1`.
  The identity `Q(U(z))=(z-U(z))²` shows that in this *particular* chart
  the resulting `1/2` order can cancel. Instead take `p=1/3`: the two
  simple zeros of `z-U(z)=(z²+z+1)/(1+2z)` leave order `5/3`, which
  does not give a rational residual.

## Keep rational work on the rational route

For work problem 38659 the released §1.2.2.4 #9 sends the source to
`Subst[Int[(A+B*u)/(u²*(a+b*u+c*u²)²),u],u,x²]/2`. If the quadratic
term is absent in the source, the literal pattern #10 takes over.
`test_trinomial_rational_handoff.py` replays both results from the release
table and checks the selected square-substitution prefixes for solved
neighbors 38654–38658. It does not replay subsequent released dispatch.

For `a=c=1,b=0`, the substitution leaves `(A+B*u)/(2*u²*(1+u²)²)`. Partial fractions over the reals give

```
( A/u² + B/u - (A+B*u)/(1+u²) - (A+B*u)/(1+u²)^2 )/2
```

`RationalHandoff.lean` checks the composition using the shared rational
terminal for the linear pole at zero and for the irreducible quadratic
at both orders. The separate real and complex square-handoff theorems
also compose the general shared rational terminal at every regular
point of 38659, without specializing `a,b,c`. These are proofs of the
handoff, not new rational downvalues or a new fallback for 38659.

For `A=2,B=3`, `test_trinomial_written_primitives.py` reads the released
square substitution and closes the displayed partial fractions with
released §1.1.1.1 #15–16, §1.1.2.1 #9–10, and §1.1.2.2 #1–2. In
particular #9 lowers the squared pole while keeping `1+u²` whole, and
#10 returns its arctangent. The test computes partial fractions over the rationals, checks the split
by exact cancellation, and differentiates the result on both real
intervals. This is a test implementation of the rational expansion, not
a replay of Rubi’s expansion strategy or overall rule priority.

## Unweighted single conic: work problem 37791

The unweighted pattern is written separately in §1.2.2.3, without a
monomial placeholder. The literal variants match `a+c*x^4` directly;
they do not require the matcher to supply a missing `b*x^2` term.
`real_unweighted_single_conic_normalizes_for` and
`complex_unweighted_single_conic_normalizes_for` cover both spellings for
nonzero `d,e`. The real and complex `unweighted_single_conic_covered_*`
theorems certify the corresponding written variants, including an
inhabited source domain. The guard witnesses above apply
without the monomial. In particular taking `p=1/3` introduces a cubic
root at a simple quartic zero, and taking `q=1/3` introduces a sixth root
after extracting the binomial radical. Neither is a rational residual.
For `FreeQ`, take `e=x²` near `x=1` with `a=c=d=1`, `p=-2` and `q=-1/2`.
Both displayed substitutions have an extra derivative term from `e'`.
The inverse identities at the point still hold, but the frozen-coefficient
Jacobian used in the residual is no longer the derivative.

For `a=c=d=e=1` in the printed problem the source is
`(1+x²)^(5/2)/(1-x⁴)²`. Use `z=x/(1+Sqrt[1+x²])`. With
`Qplus=z²+2z-1` and `Qminus=z²-2z-1`, the expansion of the written
finite-chart residual is

```
2*z/Qplus² - 2*z/Qminus² - 1/Qplus - 1/Qminus
```

Each quadratic splits into two real simple roots; the shared rational
simple- and double-pole terminals give the primitive of this expansion.
`RationalHandoff.lean` checks the resulting pullback on every regular
real interval. A separate test matches the literal finite-chart rule,
computes and checks the rational split exactly, then runs released §1.1.2.1 rules
9 and 13 and §1.1.2.2 rule 2 on the centered terms. It differentiates
the resulting real primitive on `-1<x<1`; on that interval both translated
`ArcTanh` arguments stay in `(-1,1)`. The replay does not claim that the full released matcher selects the prefix. To see the infinity charts apply at the same work
orders, take `a=2,c=-1,d=-1,e=1,x=2` for the real chart, and
`a=2,c=-1,d=1,e=-1,x=0` for the complex chart; in the latter `Sqrt[e]=i`
is constant. These are rule witnesses, not priority claims about
released integrators.

## Zero intercept in the unweighted section

The real and complex rules for `d=0` with `k=q+1/2` integral use `u=x²`.
The real multiplier is `x/Abs[x]` and the coefficient inside the residual
is `e^k/(2*Sqrt[e])`. The complex multiplier is `x/Sqrt[d+e*x²]`
and the coefficient inside the residual is `e^k/2`; keeping the moving
root in the multiplier retains its sheet. Both residuals have the factor
`u^(k-1)*(a+b*u+c*u²)^p`. Neither rule requires an integral order `p`,
since it does not split or extract a power of the quartic. The two
`*_unweighted_zero_intercept_normalizes` theorems check coverage at each
locally defined source point with these orders.

A common witness is work problem 37893 with written `a=e=1`, `c=-1`, and
`d=0`, so the integrand is `Sqrt[x²]/Sqrt[1+x⁴]`. The real rule applies
at `x=1` and `x=-1`; the complex rule applies on the principal chart
near either point. The real residual is `1/(2*Sqrt[1+u²])`. The existing
quadratic conic chart uses `z=u+Sqrt[1+u²]` and leaves `1/(2z)`. The
real primitive is `(x/Abs[x])*Log[x²+Sqrt[1+x⁴]]/2`, checked by
`zero_intercept_quotient_example` in `ZeroInterceptExample.lean`.
For the complex sheet the Python check also uses a nonreal source point
with `e=-1`, where the local source radicands avoid the principal cut.

- Without `d=0`, change just `d` to `1` in the common witness. At `x=1`
  the real formula differentiates to `1/Sqrt[2]` instead of `1`. In the
  complex formula the multiplier `x/Sqrt[1+x²]` is nonconstant, so adding
  a constant to the residual primitive changes the derivative of the
  proposed answer.
- Without the half-order test, take `d=0, e=-1, q=1, a=c=1, b=0,
  p=-1/2, x=1` in the signed-coefficient convention. The source is regular
  under both interpretations (the binomial power is integral). The real
  residual would use a nonreal coefficient; the complex result would
  require a varying square root on the principal cut.

## Coverage of the rational handoff in Lean

`ConicHandoff.lean` uses the shared rational terminal for three cases,
with separate real and principal-complex primitive statements:

- Integer orders: only bases of negative-order factors must be nonzero.
- One binomial half order and two integer orders: the finite real chart
  or the infinity chart gives a regular rational residual. Constant and
  monomial degeneracies are rational on their local sheets. The real
  proof of work problem 38782 uses this handoff on its regular domain.
- Two half orders, even weight, and zero binomial intercept: after the
  square substitution, the general quadratic chart rationalizes the
  one surviving radical. The proof keeps the real sign or the
  principal-complex phase in the multiplier. The quadratic chart requires
  nonzero discriminant and, over the reals, nonnegative leading
  coefficient; other real split charts use the factoring route.

`ConicHandoff.linear_quadratic_weight_primitive_real` and
`linear_quadratic_weight_primitive_complex` also verify this terminal
handoff for arbitrary polynomial quotients with nonzero denominator at
the source point. The inverse chart sends the image point back to that
source point, so substituting into the quotient introduces no new pole.

The handoff proves local differentiation against the original integrands.
It does not add any Rubi definitions or certify dispatch in a Rubi run.

## Constant binomial

At the other degree drop (`e=0`), released constant-factor extraction
puts `d^q` outside the integral without altering its real or principal
complex value. No exponent needs to be specialized by this step. The
number of binomial powers under the integral drops by one; the receiving
weighted quartic is no longer a single-conic input. For instance the
`e=0, d=2, f=1` specialization of a weighted work shape gives
`2^(-1/2) Int[x^10/(1+x^4)^2,x]`, a rational residual retaining the full
quartic pole order. If `FreeQ` were dropped, `d=1+x` and `q=1` would
instead put the varying factor `1+x` outside; differentiation would
add the residual primitive itself to the integrand. An undefined
constant power is not treated as an integrable one.
`ConstantTrinomialCarrier.lean` checks this normalization in both
domains; no redundant fallback is inserted.
