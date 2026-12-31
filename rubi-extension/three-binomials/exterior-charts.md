# Ordered exterior third-kind chart

For `U=a+b*x²`, `V=c+d*x²`, `W=e+f*x²`, write
`D=af−be`, `T=bc−ad`, `G=cf−de`. The `ThreeBinomialOrderedPole` rule handles
`x²/(√U√V√W)` over ℝ on its regular domain when `e<0`, `b≠0`, `D>0`, and
`T>0`. For three negative intercepts and positive slopes, label the roots
in `x²` so that the root of `V` is least and the root of `W` greatest.
Then both differences are positive. `negative_intercepts_ordered_pole_binding`
proves the existence of that binding for distinct roots on the regular real
domain. The rule follows the released rules
and the exterior chart that can use a positive intercept.

Put `L=T/G`, `w=√L√W/√U`, `k=a/(eL)` and `n=b/(fL)`. The relation
`GU=TW+DV` implies `G>0` on the source domain. It also gives the first of
the three chart factors; the others are obtained by cross multiplication:

```text
1−w²   = (D/G)(V/U)
1−k w² = (D/(−e))(x²/U)
1−n w² = D/(fU)
```

All three are positive where the source is real and regular. In particular,
there is no additional parameter test on `G`, `L` or `f`. Let `φ=ArcSin[w]`
and `S=√(−e T)`. On either real component, `F(φ|k)` differentiates to
`(x/|x|) S/(√U√V√W)`, and `Π(n;φ|k)` has the additional factor `fU/D`.
Hence the moment is

```text
(x/Sqrt[x²]) * ((D/f) EllipticPi[n,φ,k] − a EllipticF[φ,k]) / (b S).
```

The terminal has no residual. The check uses `x²−2,x²−1,x²−4` on both
real components. For the guard witnesses below, each real source is regular
at `x=2.1`, the other three numerical guards hold, and the formula fails:

| Guard removed | Factors | Failure |
|---|---|---|
| `e<0` | `1+x²,2+x²,x²` | `e=0` in the parameter and scale |
| `b≠0` | `1,5−x²,x²−1` | zero divisor `b` |
| `D>0` | `x²−4,x²−1,x²−4` | `w²=1` and `k=1`; a singular elliptic kernel |
| `T>0` | `x²−2,x²−2,x²−4` | `L=0` |

Replacing `b` by `x` in `−5+bx²,x²−1,x²−9` preserves the numerical guards
near `x=4`, but letting that parameter vary changes the derivative.
This chart does not extend to the general complex principal domain:
`−2−x²,−5−2x²,−1−x²` are positive at `x=2i` and satisfy the four parameter
guards, but `Sqrt[x²]` is on its cut. No real part or additional special
function is required for the real proof.

## The same moment without conditions on signs

A symbolic coefficient passes no sign test, so none of the terminals
above applies to it. The coordinate `y=x/√U` needs no signs:

```text
1−b y² = a/U,   dy/dx = a/(U√U),
1−(bc−ad)y²/c = aV/(cU),   c/a+(d−bc/a)y² = V/U,
```

and the same for `W`. `ThreeBinomialPoleComplex` uses the radicands with
intercept 1, `ThreeBinomialPoleReal` the plain quotients. In both, the
factor in front of the new integral has a constant square, so it is
constant near each point at which its roots don't jump. The new integrand
has a simple pole and two radicals, for which released §§1.1.2.5–6 have
rules with symbolic coefficients.

Over ℝ the plain quotients are positive wherever the integrand is real,
and `a≠0` is the only condition; the factor is 1 there. The normalized
radicands are negative there if `ac<0` or `ae<0`. Over ℂ the statement of
`ThreeBinomialPoleComplex` leaves out the points at which `aV/(cU)` or
`aW/(eU)` is a negative real or 0, where a root in the result jumps. It
needs `a≠0`, `c≠0`, and `e≠0`, and allows proportional factors: their
normalized quotient is 1. A plain quotient can be a negative constant, so
that the statement would leave out every point.
`check_pole_without_signs.py` differentiates both, and also along real
lines on which a normalized radicand is negative.

## First kind in the same ordered chart

The derivative of `EllipticF[φ,k]` above gives a second terminal:

```text
(x/Sqrt[x²]) * EllipticF[φ,k] / S
```

The derivative is `1/(√U√V√W)` on both real components because the
locally constant factor `x/Sqrt[x²]` squares to one. This formula does not
need `b≠0`: the same test also checks `U=1,V=5−x²,W=x²−1` at `x=2.1`.
The three rows for `e<0`, `D>0` and `T>0` in the table also witness
necessity for this rule: respectively `S=0`, the chart is at its singular
double-root endpoint, or `ell=0` and the parameter is undefined. The
variable-coefficient and complex-cut witnesses above apply unchanged.

The first-kind rule is written alongside the first-kind terminal in
§1.1.2.6. The literal-pattern check also finds the released §1.1.2.5
rule 33 on the same kernel. If that rule runs first, its two-radical
residual must be handled downstream; the new terminal makes no claim
of superseding that substitution or proving full dispatch.

## Second kind in the same ordered chart

The derivative of `EllipticE[φ,k]` is the derivative of `EllipticF[φ,k]`
multiplied by `1−k w²`. The chart identity for that factor therefore gives

```text
Int[x²/(U √U √V √W), x] = (x/Sqrt[x²]) * EllipticE[φ,k] / ((D/(-e))*S).
```

There are no residual integrals. With `a≠0`, this kernel and the first kind
also span the simple branch pole at `U=0`: `1/U = (1−b*x²/U)/a`.
The conditions are the same as for the ordered first kind. In the guard
witnesses, dropping `e<0` admits `e=0` in the scale and parameter;
dropping `D>0` admits the zero multiplier `D/(-e)` in the denominator;
dropping `T>0` admits `ell=0` in the parameter and `S=0` in the scale.
The derivative check uses both real components, including a constant `U`,
and verifies failure if `b` is allowed to vary. The same complex example
as above puts `x²` on the cut although all three source bases are positive.

The written §1.1.2.6 terminal precedes the extension pole raiser, which
also matches this kernel. Neither written fallback supersedes a released
rule. The literal overlap check is not a downvalue replay.

## Fourth moment without a new branch choice

To keep the second-kind residual at `U`, differentiate `xY/U`, with
`Y=√U√V√W`, before splitting the quartic monomial. Multiplication by `b`
gives the numerator over `Y`

```text
2 b d f x⁴ + b c e + (b(cf+de)+adf) x² + D T x²/U.
```

Subtract the ordered first-kind, third-kind moment, and second-kind
terminals for the last three terms and divide by `2bdf`. The resulting
§1.1.2.6 fallback has no residuals and is written before the general
quartic recurrence. That recurrence leaves `V/W`, which does not in
general have the ordered second-kind pattern. The ordered quartic
formula adds `d≠0` to the ordered pole conditions. Dropping `d≠0` allows
`U=1+x²,V=2,W=x²−1` at `x=2.1`, where the source is regular but
`2bdf=0`. The other guard witnesses in the exterior table apply here;
`D=0` also zeros the second-kind scale. As before, `f>0` follows from
`e<0` on the regular real source domain.

For `U=x²−2,V=x²−1,W=x²−4`, this closes the degree-six recurrence:
its children are the zeroth, second, and fourth moments, and the linear
combination of their primitives is checked on both components. This
is not evidence of release dispatcher precedence on that integrand.

## All even powers of the monomial on this exterior component

`ThreeRadicalEvenMoments.lean` proves termination and closure for
`x^(2j)/Y` with integral `j`. At `j<0`, `RaiseMonomialPole` leaves
indices `j+1,j+2,j+3`. It can cross zero, but only to a terminal index
`0,1,2`. At `j≥3`, `LowerMonomialDegree` leaves `j−3,j−2,j−1`, and its
order-sum divisor is proportional to `2j−2`, never zero in that range.
The rank is `2−j` for negative `j` and `j` otherwise. Both derivative
identities are obtained from the boundary `x^h Y`, with `h=2j+1` and
`h=2j−5` respectively. On the all-negative-intercept real domain the
raising divisor is also nonzero. Sorting distinct roots proves that the
needed ordered binding always exists and preserves the source product.
The resulting primitive lies in the span of the three terminal primitives
and the algebraic boundaries.

The derivative check also closes the `x^(−2)/Y` recurrence on both real
components for `U=x²−2,V=x²−1,W=x²−4`. This theorem covers mathematical
composition of the monomial steps at the three reciprocal square-root
orders; it neither covers arbitrary binomial orders by itself nor
verifies full Rubi dispatch.

## Arbitrary odd half-integer orders on this real subfamily

`ThreeRadicalHalfOrders.lean` composes the original-variable binomial
rules with the even-moment theorem. At an exponent `p−1/2` with integer
index `p<0`, the written pole-raising identity leaves three coefficients
of a polynomial in `x²`. Each child has index `p+1`, even monomial weight,
and the other two binomial orders unchanged. For `p>0`, transferring
one factor into the monomial leaves index `p−1` in both children. Thus
`|p|` decreases regardless of the monomial weight. Apply this to each
factor in turn, then use the moment rank. Distinct nonzero roots and
positive slopes supply the pole-raising guards, and the half-order
lattice excludes exponent `−1`. The resulting primitive belongs to
the span of the ordered terminals and the algebraic boundaries.

The derivative fixture on `x²−2,x²−1,x²−4` also closes the orders
`(−3/2,+1/2,−1/2)` at weight zero. This composes both binomial steps
and the monomial reductions, not just a final derivative at one
terminal. The theorem proves coverage by the mathematical steps for
this real subfamily, not actual released downvalue dispatch. It does
not handle coincident roots, other sign patterns, mixed integer/half
orders, or odd monomial weights.

### Mixed intercepts and slopes

`exterior_ordered_chart_binding` extends the binding proof to **any** real
sign pattern with at least one negative intercept, provided the slopes
are nonzero and the three roots in `x²` are distinct. A negative-intercept
factor necessarily has a positive slope on the regular source domain.
Choose the largest of its positive branch endpoints as the root of `W`.
The other two factors are positive there: each lower endpoint is smaller,
and each upper endpoint is beyond the current `x²`. Their endpoint
values give `D>0` and `G>0`. Interchange those two labels if necessary
so that `T>0`; distinct roots rule out equality. In particular, no
assumption that all slopes have the same sign is needed.

With nonzero intercepts (needed for the negative-weight recurrence),
`real_three_half_orders` now proves the entire even-weight,
three-odd-half-order subfamily on these exterior components, not just
when every intercept is negative. The derivative fixture includes both
one and two negative intercepts and a negative slope in each case. No
new written rule or new downvalue precedence is asserted here.

### Positive intercepts

`ThreeRadicalPositiveMoments.lean` closes the other nonzero-intercept
sign patterns using the written positive-intercept first kind, infinity
pole and second kind. Bind any two factors with different normalized
slopes as `U` and `W`, with `b/a < f/e`. Use the existing fourth-moment
step with algebraic part `f*x*Y/W`: the last residual is `V/(W*Y)`,
exactly the second-kind terminal in this labeling. The proof reuses the
same algebraic boundary derivative as the exterior quartic step, with
`U` and `W` interchanged.

`real_three_half_orders` selects between these sets of written
terminals. It covers the real even weights and all three odd half-orders
for distinct nonzero roots, including `x=0` for nonnegative monomial
orders. The binomial steps preserve nonnegative monomial orders, as
does the upper moment recurrence, so at zero no negative power of `x`
is introduced. `check_positive_moments.py` checks the quartic,
inverse-square, and mixed half-order compositions for both positive
and mixed slopes, including a nonzero derivative at zero.

## Unweighted simple branch pole

`ThreeBinomialOrderedBranchPole` closes `1/(U Y)`, where
`Y=√U√V√W`, in §1.1.2.5. The formula is `(F₀−b E₂)/a`, with `F₀`
and `E₂` the ordered first- and second-kind primitives above. Its
numerator differentiates to `(1−b*x²/U)/Y=a/(U Y)`. This uses no Π
term and no residual integral. The first three numerical guard
witnesses for the ordered first kind apply here too. The additional
`a≠0` guard excludes `U=x²,V=1+x²,W=x²−1`: all three bases are
positive at `x=2.1` and the other guards hold, but division by `a`
is undefined. The shared variable-coefficient and complex-cut
witnesses apply. The test also checks the primitive on both real
components with a constant `U`.

This terminal precedes the extension `SplitThreeBinomialSecondKind`
on the same written kernel. It does not move ahead of any released
rule. The literal overlap check verifies the two extension bindings,
not precedence among the release's downvalues.
