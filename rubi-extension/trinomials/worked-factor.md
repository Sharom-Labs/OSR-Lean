# Factor fallback: work problem 38135

From the [12000.org collection](https://12000.org/), integrate
`1/(Sqrt[d+e*x^2]*(a+c*x^4)^2)`. This example uses the generic real split
chart `a,d,e>0`, `c<0`, `a*e^2+c*d^2 != 0`. Work on an interval with no
zero of the quartic; take the positive square root of `d+e*x^2`.

1. In the integer-order factor rule use `b=0`, `p=-2`, `m=0`, and `q=-1/2`.
   Put `s=2*Sqrt[-a*c]` and `U=2*c*x^2+s`, `V=2*c*x^2-s`.
   The discriminant is positive. Since `U*V=4*c*(a+c*x^4)`, and the
   exponent is an integer, the written multiplier is `(4*c)^2`.
   The residual integrand is `(d+e*x^2)^(-1/2)*U^(-2)*V^(-2)`.
2. A mathematical verification can rationalize the remaining radical by `y=x/Sqrt[d+e*x^2]`.
   Then `dy/dx=d/(d+e*x^2)^(3/2)`, `x^2=d*y^2/(1-e*y^2)` and
   `dx/Sqrt[d+e*x^2]=dy/(1-e*y^2)`. The two residual binomials are
   `(2*c*d*y^2+s*(1-e*y^2))/(1-e*y^2)` and
   `(2*c*d*y^2-s*(1-e*y^2))/(1-e*y^2)`. Including the multiplier,
   the differential becomes `N(y)/P(y)^2 dy`, with
   `N(y)=(1-e*y^2)^3` and `P(y)=a*(1-e*y^2)^2+c*d^2*y^4`.
3. Write `r` for each of the four roots of `P`, namely both square roots of
   each of `(a*e ± d*Sqrt[-a*c])/(a*e^2+c*d^2)`. They are simple and
   nonzero under the chosen assumptions. Put
   `A_r=N(r)/P'(r)^2` and
   `B_r=N'(r)/P'(r)^2-N(r)*P''(r)/P'(r)^3`.
   The principal parts `A_r/(y-r)^2+B_r/(y-r)` sum to `N/P^2`:
   their difference has no poles and tends to zero at infinity.
4. For each real `r` take `-A_r/(y-r)+B_r*Log[Abs[y-r]]`. For each pair
   `r=h+i*k`, `conjugate(r)` with `k>0`, set `z=y-h` and write
   `A_r=A+i*B`, `B_r=C+i*D`. Take the real expression
   `-2*(A*z-B*k)/(z^2+k^2)+C*Log[z^2+k^2]-2*D*ArcTan[z/k]`.
   Sum these terms and replace `y` by `x/Sqrt[d+e*x^2]`. Differentiation
   recovers the principal parts, and the change of variable recovers the
   original integrand. In the complex chart use
   `-A_r/(y-r)+B_r*Log[(y-r)/(y0-r)]` for every pole, locally at any
   regular center `y0`, with the radical kept on its original sheet.

## Integer orders with symbols

For an integer order of -2 or lower the conic charts of §1.2.2.3 give a
rational function whose denominator is a power of a quartic in the square
of the new variable, and with symbols nothing factors it. The integer
factor rules therefore come first. `FactorIntegerGeneral` and
`FactorIntegerReal` need a nonnegative discriminant.
`FactorIntegerComplex` and `FactorIntegerLiteralComplex` need only
`c≠0`: over ℂ the constant root always has a value, and an integer power
of a product has no phase. They have no statement over ℝ, where the root
of a negative discriminant is not defined.

`SplitThreeBinomialPoles` in §1.1.2.5 then separates the two factors:

```text
(ad-bc) U^p V^q = d U^(p+1) V^q - b U^p V^(q+1),   U=a+b x², V=c+d x².
```

Each use lowers the total pole order by one. It ends with one integer pole
beside `(d+e*x^2)^q`, for which the released recurrences of §§1.1.2.3 and
1.1.2.5 have rules. If the discriminant is 0 the two factors are equal and
the released rule for a square applies. `check_integer_poles.py` applies
both steps for orders down to -4, real and complex parameters, and both
signs of the discriminant.

## Literal rule trace status

The literal biquadratic rule `FactorIntegerEven` matches the weighted
work shape without binding a missing `b*x^2` term. The unweighted
literal factor rule handles the unit-weight case 38135. Step 1 emits
the three binomial powers directly, rather than relying on
an unwritten rewrite of even powers of `Abs`. The same integer-order rule
has separate real and complex proofs under its written discriminant guard. The receiving finite Euler
rule uses `z=x/(Sqrt[d+e*x^2]+Sqrt[d])` and the inverse
`X=2*Sqrt[d]*z/(1-e*z^2)`. After matching the three-binomial pattern with
`m=0` and orders `-1/2,-2,-2`, its `ExpandIntegrand` call gets

```
2 / ((1-e*z^2)*(2*c*X^2+s)^2*(2*c*X^2-s)^2)
```

The outside factor is still `(4*c)^2`. As a single rational function the
scaled residual equals

```
2*(1-e*z^2)^7 / (a*(1-e*z^2)^4+16*c*d^2*z^4)^2
```

`factor_example_euler` checks this differential identity over a real or
complex square-root sheet. It describes the input to the remaining rational
stage; it is not a dispatch rule. For `a=d=e=1,c=-1`, put `Q±=z²±2z-1` and `S=z²+1`.
The scaled residual has this partial fraction expansion:

```
 z/(4 Q+²) - z/(4 Q-²) - 1/(2 Q+) - 1/(2 Q-)
 - 1/S + 4/S² - 6/S³ + 4/S⁴
```

The two real-root quadratics go to the simple and double linear-pole
terminals. The quadratic `S` stays whole and goes to the irreducible
quadratic terminal at orders one through four. `RationalHandoff.lean`
checks the complete real primitive of this instance, including the Euler
pullback. An isolated downvalue match confirms both transitions from the literal
source to the corresponding factor rule and then to the receiving
Euler rule, for the unit-weight and `x^10` specializations. It stops
at `ExpandIntegrand`. For the unit-weight example, a separate test matches
the literal single-conic fallback and computes the partial fractions
of its residual, which is the same scaled rational function. It checks
the split exactly and replays the released centered
quadratic rules after that split. Rules 9 and 10 of §1.1.2.1 handle
orders one through four at `S` without splitting it; rule 13 and
§1.1.2.2 rule 2 close the two translated real-root quadratics.
The resulting real derivative is tested on `-1<x<1`. This does not
claim that the assembled release chooses this expansion or tries the
fallbacks in the isolated order.

The unit-weight replay also composes the actual J factor downvalue
with the receiving `UnweightedQuadraticConic` downvalue, reads the
resulting `ExpandIntegrand` argument, and computes and checks the split
on that argument before running the same released terminals. It verifies
the derivative of the returned expression, including J’s outside factor.
Run the test with `RUBI_RECEIVER_ROOT` set to a checkout containing the
receiving rules if they are not present in the current checkout. This is
an end-to-end replay of that route, not an assertion that the complete
Rubi dispatcher takes it.

## Conditions and chart checks

- Without `c!=0`, take `a=1`, `b=c=0`, `p=1`, and unit weight. The source
  is nonzero but both new bases vanish identically. This example requires
  the degree-drop route instead of the factor fallback.
- Without the real discriminant guard, take `a=c=1`, `b=0`, `p=1/2`,
  and unit weight. The original positive quartic has a real square root,
  but the new real constant square root would have radicand `-4`.
- Without the integer guard in the direct handoff, take `a=1`, `b=0`,
  `c=-1`, `x=1/2`, `p=1/2`, and unit weight. The quartic is positive, but
  one of the new factors is negative and has no real square root.
- For a real split sample in the worked problem take `a=d=e=1`, `c=-2`,
  and `x=1/2`. For a complex sample take the same coefficients and
  `x=(1+i)/2`: neither the original varying bases nor the new ones
  meet their principal cuts at this point. For a genuinely nonreal
  constant root, `a=c=d=f=1`, `b=e=0`, `m=q=0`, `p=1/2`, `x=1`
  gives the two bases `2+2i` and `2-2i` and a source base of `2`.

The unweighted rules have the same instance and counterexamples: the worked
integrand already has unit monomial weight. Their proof uses the same real and
complex factor identities, with just the binomial power as the unchanged
carrier. The more specific shared-factor rule precedes this fallback.

The two written weighted factor statements were checked against their
Lean counterparts at the first hand-in.
`check_formulas.py --first-hand-in` differentiates the explicit primitive
above at three points on each of two real intervals and three on the
principal complex chart; it uses the source integrand, not a stored answer.

`Written.real_signed_handoff` verifies that the two absolute factors really
are fixed-coefficient signed binomials near each real source point. Separately,
`Written.complex_recentered_handoff` divides each complex factor by its
value at the center. The two rescaled bases are then one at the center and
avoid the cut nearby, with the original quartic power at the center as their
multiplier. These are local chart theorems; the written complex fallback
still uses its original joint principal chart.

## Direct positive-binomial trace: work problem 38978

Take `(a,b,c,d,e)=(2,3,1,1,3)` in
`x²*Sqrt[d+e*x²]/Sqrt[a+b*x²+c*x⁴]`. This is the positive-intercept
chart of the work problem. Unlike the integer-order example above, it
reaches the written three-binomial elliptic terminals without a rational
expansion over algebraic poles.

1. The positive split has `p=-1/2`, `s=1`, and lower intercept `2`.
   Set `U=4+2*x²`, `V=2+2*x²`, `W=1+3*x²`, and
   `Y=Sqrt[U]*Sqrt[V]*Sqrt[W]`. The residual is
   `2*Int[x²*W^(1/2)*U^(-1/2)*V^(-1/2),x]`.
2. The three-binomial positive-power rule applied to `W` replaces this
   by `2*Int[x²/Y,x]+6*Int[x⁴/Y,x]`. Its fourth-moment rule, with
   binomials ordered `U,V,W`, has `k=24`, `c0=4`, and `c2=40` in its
   algebraic coefficients. Substitution and collection give
   `3*x*Sqrt[U]*Sqrt[V]/(4*Sqrt[W]) - Int[1/Y,x] - 8*Int[x²/Y,x]
   - (5/2)*Int[(V/W)/Y,x]`. `factor_example_moments` verifies this
   derivative identity for every real `x`.
3. The three terminals have normalized slopes `1/2,1,3`. Put
   `phi=ArcSin[Sqrt[5/2]*x/Sqrt[W]]` and
   `S=Sqrt[5/2]*Sqrt[4]*Sqrt[2]`. The first-kind, infinity-pole,
   and second-kind rules respectively return `F/S`, `(Pi-F)/(3*S)`,
   and `2*E/S`, where `F=EllipticF[phi,4/5]`,
   `E=EllipticE[phi,4/5]`, and `Pi=EllipticPi[6/5,phi,4/5]`.
   The characteristic denominator is `1/W`, which is positive.
   The final answer, with no residual integral, is

   ```
   3*x*Sqrt[U]*Sqrt[V]/(4*Sqrt[W]) + ((5/3)*F-(8/3)*Pi-5*E)/S
   ```

The positive-leading split uses the **upper** intercept: it suffices
that one factor is nonnegative everywhere, since a positive quartic
forces the other factor to have the same sign. Integral powers use
ordinary signed factors even on a negative quartic chart.

- Without `c>0`, take `a=1,b=0,c=-1,p=-1/2,x=0` and unit weight. The
  upper intercept is `2` and the source is defined, but the scale `4c`
  is negative.
- Without the upper-intercept guard, take `a=2,b=-3,c=1,p=-1/2,x=0`
  and unit weight. Both residual factors are negative although the
  source is positive.

## Reversed lower factor: work problem 38414

Take `a=d=1,b=0,c=-1,e=2,m=0,q=1/2,p=-1/2`. On `x²<1`
the upper factor is `2(1-x²)`, the reversed lower factor is `2(1+x²)`,
and the multiplier is `2`. The resulting inverse product of radicals
carries the numerator `1+2x²` after rationalizing the weight's square
root. Use the three-binomial third-kind terminal with normalized slopes
`-1,1,2` and amplitude `phi=ArcSin[Sqrt[3]*x/Sqrt[1+2*x²]]`.
The characteristic `2/3` has `1-(2/3)*Sin[phi]^2=1/(1+2*x²)`;
the primitive is `EllipticPi[2/3,phi,1/3]/Sqrt[3]`.

- Without `c<0`, take `a=-1,b=0,c=1,p=-1/2,x=2` and unit weight.
  The discriminant is positive but the scale `-4c` is negative.
- Without the discriminant guard, take `a=c=-1,b=0,p=-1,x=0`
  and unit weight. The original inverse quartic exists but the real
  constant square root requires the square root of `-4`.

`WorkedSplitExample.lean` verifies both explicit primitives using the
shared `OSR.RubiExtension.Toolkit.LegendreReal` module.

## Negative-leading literal biquadratic at half order

With `a=1,c=-1,d=1,e=2,p=-1/2,q=1/2`, the unweighted written
`FactorNegativeEvenReal` rule sends the specialization of 38414 to
`2 Int[Sqrt[1+2*x^2]/(Sqrt[2-2*x^2]*Sqrt[2+2*x^2]),x]` on `x²<1`.
The weighted selector keeps the same factors for nonzero even orders;
for example it also applies with `m=-2` at `x=1/2`. The unit-weight
terminal is `EllipticPi[2/3,ArcSin[Sqrt[3]*x/Sqrt[1+2*x^2]],1/3]/Sqrt[3]`;
`worked_negative_split_example` checks its derivative. The literal
matcher tests the factor step, not the priority of the receiving rules.

- Without `c<0`, take `a=-1,c=1,p=1/2,x=2`: the quartic is positive,
  but the proposed real power of `-4c` is undefined.
- Without the discriminant guard take `a=c=-1,p=-1`; the source is
  regular but the two new real factors use `Sqrt[-4]`.
- If `c` is allowed to depend on `x`, for example `c=-(1+x²)` with
  `a=1,p=-1/2` near `x=1/2`, the multiplier is not constant and the
  derivative acquires a term proportional to the residual primitive.

## Literal biquadratic on the principal complex chart

`BiquadraticFactorComplex` removes the absent quadratic term in both
sections without constraining the constant discriminant. For `a=c=1`
the factors are `2*x^2+2*I` and `2*x^2-2*I`, which at `x=1/2` are
both off the negative real axis. The positive source quartic there
has a regular principal square root. The unweighted rule retains the
binomial power, and the weighted rule retains both it and the monomial
power (for example `m=-2` in 38350). The two factors multiply to four
times the quartic here; the written quotient uses the unsplit power
explicitly so it retains the phase on other joint charts.

- Dropping `c!=0` permits `a=1,c=0,p=1`, when the source quartic power
  is one but both proposed factors vanish and the quotient is undefined.
- Dropping `FreeQ` allows `a=1,c=1+x^2,p=1`. Near `x=1/2` both factors
  are off the cuts, but the proposed multiplier `1/(4*(1+x^2))`
  varies, giving an extra derivative term.

## Positive-leading literal biquadratic at half order

For `a=-1,c=1,d=1,e=2,p=-1/2,q=1/2` at `x=2`, both factors
`2*x^2+2` and `2*x^2-2` are positive. The rule hands off their
inverse square roots and keeps the original binomial and weight,
with multiplier `2`. The literal tests exercise unit weight and
`m=-2`. `split_biquadratic_normalizes_real` proves that the positive-
and negative-leading sign selectors are disjoint and jointly cover
every regular source point of a real split biquadratic with `c!=0`.

- Without `c>0`, take `a=1,c=-1,p=-1/2,x=1/2`. The original
  quartic is positive, but the proposed scale `4c` is negative.
- Without the discriminant guard, `a=c=1,p=-1/2` has a regular
  source but the factorization would call for the real `Sqrt[-4]`.
- Without `FreeQ`, let `c=1+x²` and `a=-1,p=-1/2` near `x=2`.
  The proposed factor pulled outside the integral depends on `x`.

## Unweighted literal handoff with a quadratic term

The two real sign selectors also match without a monomial carrier. With
`D=1+2*x²`, `p=-1/2` and `x=1/2`, take either `T=2+3*x²+x⁴` or
`T=2-x²-x⁴`. The first rule passes `4+2*x²` and `2+2*x²`; the second
passes `2-2*x²` and `4+2*x²`. Both keep `D^q` symbolically and pull out
`2`, with no absolute values on the residual factors. The literal tests
verify both downvalues before the absolute-value fallback.

| Omitted guard | Failure |
|---|---|
| `c>0` | `a=2,b=1,c=-1,p=-1/2,x=1/2` has a positive source and upper intercept but the scale `4c` is negative. |
| Upper intercept `>=0` | `a=2,b=-3,c=1,p=-1/2,x=1/2` has a positive source and real discriminant but both residual bases are negative. |
| `c<0` | `a=2,b=3,c=1,p=-1/2,x=1/2` has a positive source and real discriminant but the proposed scale `-4c` is negative. |
| Discriminant `>=0` in the negative-leading rule | `a=c=-1,b=1,p=-1,x=0` has a regular source but the new bases require `Sqrt[-3]`. |
| `FreeQ` | In the first chart take `a=-1,b=1,c=1+x²` near `x=1`; in the second take `a=2,b=-1,c=-(1+x²)` near `x=1/2`. At order `-1/2` the pulled-out factor varies in each case. |

The integral-order rule covers a point neither sign selector matches:
`a=2,b=-3,c=1,p=-2,x=1/2`, with an arbitrary order `q` on `D=1+2*x²`.
The upper intercept is negative and both factors are negative at the
sample point. The ordinary powers `(2*x²-2)^(-2)` and `(2*x²-4)^(-2)`
are still defined, with constant multiplier `16`. The complex version
keeps the same integer powers, without absolute values or a phase quotient.

- Without `c!=0`, let `a=1,b=-1,c=0,p=-2`; one residual factor is identically
  zero but the original quartic power is regular at `x=1/2`.
- Without the real discriminant guard use `a=b=c=1,p=-2,x=1/2`; the
  regular source would require a real square root of `-3` in the split.
- Without the integral-order guard change the witness to `p=-1/2`:
  the quartic is positive but its ordinary factors are negative.
- Without `FreeQ` the varying positive `c` above also makes the multiplier
  vary at `p=-2`, so the pulled-out factor gives a spurious derivative term.

`split_quartic_normalizes_real` checks the selector on the whole regular
real source domain when the discriminant is nonnegative and the quartic
coefficient is nonzero. Integral orders can use ordinary factors. For
other orders the negative-leading chart or the positive-leading chart
with nonnegative upper intercept also uses ordinary factors. The
remaining case uses the absolute-value fallback. This is coverage of
the factorization step, not a claim that the receiving rules integrate
every absolute-value residual.

`complex_factor_applies_at` checks the precise local domain of the complex
factor rule. On a regular principal source chart it applies at the same
point exactly when both factor bases are in the slit plane. Nearby usable
points do not make a point on a factor cut usable. For example, take
`a=2,b=-3,c=1,p=-1/2,x=1/2`: both scaled factors are negative, while the
unsplit quartic is positive and its principal power is regular. The
existing complex factor rule does not cover that point.
