# Three quadratic binomials: proof status

The original-variable pole-raising rule and the worked case are in
[first-hand-in.md](first-hand-in.md). This is a rule-level proof, not a
coverage theorem for the family. The following are verified derivative or
algebra lemmas in `OSR/RubiExtension/Toolkit/`:

| File | Proved |
|---|---|
| `SquareNormalization.lean` | Half-order normalization at the original base, odd square pullback, and even pullback with the signed sheet value. |
| `CubicHermite.lean` | The finite-pole recurrences and their order-lowered residuals, Bézout cancellation for a squarefree radical, reduced representative modulo a monic factor, and the top-degree cubic subtraction. For a monic quadratic factor, the inverse of a nonzero linear remainder can be computed by its explicit adjugate and positive real norm, without splitting that factor. |
| `RationalTerminal.lean` | Derivative of the conic coordinate and its pullback, monomial and higher-pole primitives, real and complex simple-pole primitives, and a real irreducible quadratic terminal and recurrence. |
| `AlgebraicCharts.lean` | Differential transformation under fractional linear maps and the reciprocal quartic-to-cubic formula at a simple branch point. |
| `RealCubicCharts.lean` | All four sign components for a split real cubic: affine on each bounded component, reciprocal on each unbounded one, and reflection for the opposite leading sign. |
| `LegendreReal.lean` | Real first-, second- and third-kind terminal derivatives; a signed arcsine first-kind seed for the original three binomials with positive intercepts, including at zero. |
| `LegendreComplex.lean` | Complex first-, second- and third-kind terminal derivatives on the common principal chart. These use a supplied analytic square root for the amplitude variable, not elliptic curve re-centering. |
| `WeightedPole.lean` | Both hypergeometric arguments for symbolic monomial order, absence of parameter resonance at nonintegral order, and complementarity of their local cut tests. |

The complex re-centering coverage lemma and its exact scope are recorded
in [local-coverage.md](local-coverage.md#one-complex-re-centering-at-regular-points).
This does not complete the family-wide Rubi dispatch proof or the audit
of cancellations at all vanishing source bases. No held-out cases have
been opened.

## Monomial pole rule (B2)

For `F=x^m U^p V^q W^r`, `k=(m+1)ace` and

```text
R = (m+1)(b V W + a d W + a c f)
    + 2(b(p+1) V W + d(q+1) U W + f(r+1) U V),
```

subtract the derivative of `x^(m+1) U^(p+1) V^(q+1) W^(r+1)/k`.
The resulting integral is `−1/k` times the integral of
`R x^(m+2) U^p V^q W^r`. The derivative identity follows from
`UVW−ace=x²(bVW+a dW+a c f)`; the residual increases `m` by at least two
and does not reduce any of the binomial exponents. Use the rule below
`m=−1`, after collecting zero-intercept factors into the monomial.

An instance is `m=−4,p=−1/2,q=−3/2,r=1/2` with `U=1+x²`,
`V=2+2x²`, `W=3+x²` near `x=1/2`. It has `k=−18`. Changing only `m`
to `−1` makes `k=0` while the integrand remains regular there; for
larger `m` the pole measure does not decrease. Replacing any one of
`a,c,e` by zero, separately, also makes `k=0` at a regular point near
`x=1/2`. That factor belongs in the
monomial before this rule is used. The same examples extend locally over
ℂ at the indicated point.

## Toolkit composition

- `SquareNormalization.lean` assembles the three integer or half-integer
  powers on the product sheet without replacing a product of roots by the
  principal root of a product. `CollectQuadraticMonomial.lean` proves the
  integer zero-intercept normalization independently of dispatch.
- `FiniteHermite.lean` iterates the branch-pole step to a polynomial and
  the nonbranch step to a simple pole, without splitting the factor.
  `PolynomialHermite.lean` then proves reduction of any polynomial part
  to an affine remainder. These are proofs that the steps end, not
  implementations of a new reduction procedure in Rubi.
- `SplitQuartic.lean` gives a real chart for each positive component of
  a split quartic by moving the smallest root to infinity and reversing
  the order of the three remaining roots. `RealChartTerminal.lean`
  proves the orientation scale is locally constant and transports all
  three real Legendre kernels. These are chart and terminal lemmas, not
  yet a coverage theorem for the three-binomial rules.

## Positive-intercept rational chart (B4)

`QuadraticConic.lean` proves the `Subst` rule in `1.1.2.6.m`. With
`α=√a`, `y=x/(√U+α)`, and `D=1−by²`, put `X=2αy/D`. Then
`dy/dx=D/(2√U)` and the residual is

```text
2 X^m (a+b X²)^(p+1/2) (c+d X²)^q (e+f X²)^r / D.
```

There is no ordinary secant denominator `x−x₀`. In the real proof the two
roots in the denominator cannot sum to zero because `α>0`; in the complex
proof their real parts are positive on the source chart. `D≠0` follows
from `D=2α/(√U+α)`, not an additional condition on the input.

For instance take `m=2,p=−3/2,q=−1,r=2` and `U=3−x²/4`, `V=1+x²`,
`W=2+x²` near `x=1`. If only the intercept guard is dropped, choose
`a=0,b=1/4`: the integrand is regular at 1 but `D=0` for the proposed
substitution. Changing just one of `m,q,r` from its displayed integer to an integer
plus `1/2` leaves a nonrational factor in the residual: use the simple
zero of `X(y)` at `y=0` or a simple zero of the corresponding binomial
after composition. For `p+1/2`, add `1/3` instead: `a+b X²` is a square
with a double zero, and its order there becomes nonintegral. The same
rationality tests apply over either field. A different Euler chart,
verified in `EvenConic.lean`, uses `√U+√b x` if the intercept is negative
and the source binomial is positive on a real neighborhood.

## Fixed complex first-kind chart (B3)

`ComplexThreeRadicals.lean` verifies the signed arcsine formula on the
written complex chart, including the regular origin. If the normalized
slopes are real, `ComplexAffineRootRatios.lean` proves that the two
quotient radicands are off their cuts everywhere on the source domain;
the sign correction is then exactly one. Its corollary is the usual
first-kind formula for the three original positive-intercept binomials
with real parameters. This does not supply a rule for arbitrary complex
coefficients, and does not use re-centering.

The written first-kind terminal is now `ThreeBinomialFirstKind.lean`, in
`1.1.2.6.m`, with a TSV entry. It is the `1/(√U√V√W)` residual terminal,
not a claim that all second- and third-kind residuals have been dispatched.

| First-kind obligation | Witness |
|---|---|
| Rule applies | `(a,c,e)=(1,1,1)`, `(b,d,f)=(-1,1,2)`, `x=1/2`. The three radicands are `3/4,5/4,3/2`; the rule gives `EllipticF[ArcSin[1/√2],1/3]/√3`. Its derivative at the witness is `√(32/45)`. |
| `a>0` | Set `(a,c,e)=(0,1,1)`, `(b,d,f)=(1,1,2)`, `x=1`. The source is regular; `b/a` is undefined. |
| `c>0` | Set `(a,c,e)=(1,0,1)`, `(b,d,f)=(-1,1,2)`, `x=1/2`. The source is regular; `d/c` is undefined. |
| `e>0` | Set `(a,c,e)=(1,1,0)`, `(b,d,f)=(-1,1,2)`, `x=1/2`. The source is regular; `f/e` is undefined. |
| `f/e>b/a` | Set `(a,c,e)=(1,1,1)`, `(b,d,f)=(2,1,2)`, `x=1/2`. The source is regular but the gap is zero. This is a collision, not a singularity of the integral. |
| `d/c` real (complex statement) | Take all intercepts one, `b=0`, `f=1`, `d=-1+2i`, and `x²=i`. All source radicands `1,-1-i,1+i` are off the cut, but the second quotient radicand is `(-1-i)/(1+i)=-1`. The written `EllipticF` is not defined on its slit chart. The real statement needs no separate reality test. |

The omitted-intercept witnesses test the positivity hypotheses *and their
implied quotient definedness*. Negative nonzero intercepts also cannot be
admitted indiscriminately: the real output takes the square roots of the
intercepts even at regular source points with positive radicands.

`LegendreReal.lean` also proves the signed second- and third-kind kernel
identities in the original variable, at zero as well as off zero. They use
`(EllipticF-EllipticE)/k` for the linear remainder in the squared amplitude,
and the real `EllipticPi` for a retained simple pole. They are toolkit
identities, not additional written rules.

## Second-kind residual (B3)

`ThreeBinomialSecondKind.lean` proves the written terminal for
`U^(-1/2) V^(1/2) W^(-3/2)` separately over ℝ and ℂ. The weight `V/W`
turns the first-kind differential into the second-kind differential:
`(e/c) V/W = 1-k sin(φ)^2`. The result is `(c/e) EllipticE[φ,k]/scale`;
it has no denominator `k` and no residual integral. On the complex chart
`ComplexThreeRadicals.lean` also proves the signed `F-E` and `Pi` kernel
identities, the latter with the explicit extra slit test on the pole.

The first-kind table's five guard-omission examples also witness failure
here: the three original powers are defined on a neighborhood in each
case, and the same coefficient, amplitude or parameter is undefined.
In the nonreal middle-slope example the complex `EllipticE` radicand is
`-1`, on its cut. For applicability, use the same instance with intercepts
one, slopes `(-1,1,2)` and `x=1/2`. The rule gives
`EllipticE[ArcSin[1/√2],1/3]/√3` and its derivative there is
`(5/6) √(32/45)`. Taking the middle slope equal to the largest instead
gives `k=0`, with a regular result and derivative.

`ThreeRadicalInfinityPole.lean` proves the `x²/(√U√V√W)` third-kind
terminal in normalized positive-intercept coordinates on the real and
complex source domains, with `γ ≠ 0`. For the characteristic `n=γ/(γ−α)`
the pole factor is exactly `1/(1+γx²)`, so the complex domain needs no
additional cuts. `ThreeBinomialInfinityPole.lean` proves the written
original-coefficient rule separately over ℝ and ℂ. At `γ=0` the written
quotient by `γ` is replaced by the linear second-kind remainder.

For applicability, the first-kind instance with intercepts one, slopes
`(-1,1,2)` and `x=1/2` gives characteristic `2/3` and parameter `1/3`.
The derivative is `(1/4) √(32/45)`. Its five guard-omission witnesses
apply to the common conditions; in the omitted-`e` witness keep `f=2`
so the separate `f≠0` guard still holds. For the `f≠0` guard itself take
all intercepts one and slopes `(-1,1,0)`. The source is regular at
`x=1/2` but the written result is a zero numerator divided by zero.

### Worked elliptic residual: work problem 12353

Take intercepts one and specialize the slopes to `(b,d,f)=(3,1,-1)`
in `1/((a+b x²)^(3/2) √(c+d x²) √(e+f x²))`. Name the factors
in the order `U=1−x²`, `V=1+x²`, `W=1+3x²` for the terminal rules.
Then `2x/√W` is the signed argument, the elliptic parameter is `1/2`,
and `1/W = (3 V/W − 1)/2`. Thus the integrand is `3/2` times
`√V/(√U W^(3/2))` minus `1/2` times `1/(√U√V√W)`.
The split is written in `1.1.2.5.m` and proved in
`SplitThreeBinomialSecondKind.lean`. Its only coefficient test is
`c*f-d*e != 0` since `fV-dW=c*f-d*e`. Dropping it allows `V=1+x²`,
`W=2+2x²`, with a regular source at `x=1/2` but zero divisor.

Released §1.1.2.5 rules 33 and 35 match the respective first- and
second-kind children. Taking `W` as their substitution denominator gives
`y=x/√W`; their prefactors simplify to one on this chart, and their
inner integrands are `1/(√(1−2y²)√(1−4y²))` and
`√(1−2y²)/√(1−4y²)`. Released §1.1.2.3 rules 45 and 51 accept these
bindings and give `EllipticF[φ,1/2]/2` and `EllipticE[φ,1/2]/2` after
substitution, with `φ=ArcSin[2x/√(1+3x²)]`. The result is
`(3 EllipticE[φ,1/2] − EllipticF[φ,1/2])/4`. Differentiation gives
`(3V/W−1)/(2√U√V√W) = 1/(√U√V W^(3/2))`, including the origin.
This records valid rule bindings for the specialization, not a replay of
actual rule selection on the symbolic work row.

The general pole-raising rule also has a literal unweighted pattern
(`RaiseUnweightedQuadraticPole.lean`, `1.1.2.5.m`). Its boundary uses
`x` itself rather than a power pattern that would have to bind an absent
factor to `x^0`. The residual and divisor are those of the first hand-in
with `m=0`. The same applicability and guard witnesses specialize to
that case. The first/second-kind split precedes this more general step
when both match, and the released productive rules precede both.

## Symbolic monomial order (B5)

`RaiseWeightedQuadraticPole.lean` proves the written shift from `p` to
`p+1` in `(g x)^m (a+b x²)^p`. It divides by `-2 a (p+1)`, never a
linear combination of `m` and `p`. The example `g=2, m=1/2, a=b=1,
p=-2` gives
`x (2x)^(1/2)/(2(1+x²)) + (1/4) ∫ (2x)^(1/2)/(1+x²) dx`.
Dropping `p<-1` admits `p=-1`, when the written divisor is zero and the
source is regular at `x=1`. Dropping `a≠0` admits `a=0` with `b=1`
and `p=-2`; that pole belongs to the monomial at zero and this divisor
vanishes even though the source is regular at `x=1`.

`WeightedMonomial.lean` proves the terminal with the original scaled
factor left intact. The example `g=2, m=1/2, n=-2` gives
`-2(2x)^(1/2)/x`. Dropping the denominator test allows `m=1/2, n=-3/2`,
where the source is regular at `x=1` but the answer is logarithmic.

`WeightedPole.lean` proves that for every nonintegral order and nonzero
pole, one of the two Gauss hypergeometric arguments is on its domain
at every regular point. This is a local chart theorem; it does not
assert that Rubi selects the chart for a held symbolic variable, or
that rational splitting has already dispatched all three symbolic rows.

### B5 rational split in the original variable

Write `U=a+b*x²`, `V=c+d*x²`, `W=e+f*x²`, and `Z=(g*x)^m`.
The pairwise rule uses `dU-bV=ad-bc` and leaves `W^r` alone. Its two
children raise `p` or `q` by one and decrease the total negative integer
pole order by one on the rational branch. In particular the rule is not
restricted to `r=1`: for three distinct negative integral orders, repeat
on any pair until only a single quadratic pole remains in each term.
The two-factor residual has its own written rule so this does not rely
on Rubi matching a missing third factor. Coincident factors are collected first by the weighted collection rule,
which now keeps the whole factor `(g*x)^m` even when `g≠1`. At a single
pole with affine numerator `N=A+B*x²`, the numerator rule uses
`bN=(Ab-Ba)+BU`. Both children lose that numerator.

For three genuine poles, the check reads the written rule at exponents
`(-2,-1,-2)` and intercepts `(1,2,3)` with unit slopes. It then repeats
the recurrence down to single poles and checks the final primitive on a
real and a complex input. The existing `r=1` specializations remain
covered. The three- and two-factor guards and right-hand sides are checked against
the real and complex Lean rules. The fallback stays after productive
released rules; the check does not run the released matcher. The agreement check reads each written rule by its
identifier, checks that every label has one downvalue, and compares the
printed guards rather than the optional/default restrictions inferred
from literal Mathematica patterns.

The [symbolic work-row check](symbolic-work.md) verifies all coefficients
without specializing the parameters.

For the work rows 12474, 12481, and 12488, specialize to `g=2`, `m=1/2`,
`N=1+2*x²`, `U=1+x²`, `V=2+x²`. The coefficients of
`(1/U,1/U²,1/U³;1/V,1/V²,1/V³)` respectively are
`(-3,3,-1;3,0,0)`, `(-7,4,-1;7,3,0)`, and `(-12,5,-1;12,7,3)`.
`check_weighted_poles.py` checks the repeated split exactly, then
differentiates the specialized primitives in both charts. The Lean
corollaries `weighted_pole_real` and `weighted_pole_complex` instantiate
the chart lemma with the registered hypergeometric head. This is not a
check of released-rule precedence or symbolic chart selection by Rubi.

- Dropping `ad-bc != 0` allows `U=V=1+x²`, with a regular source at `x=1`
  and a zero divisor in the result. Coincident poles need merging, not this split.
- Dropping the integral-order condition for either order allows it to be
  `-1/2`; its child is then `+1/2`, not a pole removed by this rational split.
  Dropping negativity allows that order to be `+1`, with a child of order
  `+2`; the pole-order measure does not decrease in that child. The identity
  itself still holds in these cases, but the residual contract does not.
- For the numerator rule take `U=1+x²`, `N=1+2*x²`, `p=-2`:
  the children have coefficients `-1,2` at orders `-2,-1`.
  Dropping `b != 0` admits `U=1`, where the rule divides by zero though the
  source is regular at `x=1`. Dropping `B != 0` admits `N=1`; the first
  residual then reproduces the source unchanged.

## Finite nonbranch pole with two radicals (B3)

`TwoBinomialFinitePole.lean` and `1.1.2.5.m` cover `1/(W√U√V)` for
positive intercepts of `U,V`, radical slopes `α<γ`, and a normalized
pole slope `δ` between `min(α,0)` and `max(γ,0)`, inclusive, except
`δ=γ`. The pole intercept `e` need not be positive, and over ℂ it need
not be real. The formula uses `(γ EllipticF − δ EllipticPi)` with the
signed arcsine amplitude and characteristic `(γ−δ)/(γ−α)`.

The complex proof uses the slit tests for the two radical slopes and
for the constant slope zero. This includes `0≤δ<α<γ` and `α<γ<δ≤0`,
which are not between the two radical slopes. The real derivative proof
uses nonvanishing of the pole rather than a complex slit condition;
the common written rule still needs the two interval bounds for ℂ.
At `δ=α` the same formula gives the branch-pole specialization, though
proportional-factor collection precedes it. At `δ=γ` this form divides
by zero; the pole must be collected or handled by a branch recurrence.

| Obligation | Witness |
|---|---|
| Rule applies | `U=1−x²`, `V=1+2x²`, `W=1+x²`, `x=1/2`. The amplitude is `arcsin(1/√2)`, parameter `2/3`, characteristic `1/3`, and derivative `8√2/15`. The checks also use slope triples `(2,3;1)` and `(−3,−2;−1)`, in the order `(α,γ;δ)`. |
| `a>0` | `U=−1+x²`, `V=1+2x²`, `W=1+x²`, `x=2`: all other guards and the real source hold, but `√a` is undefined over the reals. |
| `c>0` | `U=1−3x²`, `V=−1+x²`, `W=1−2x²`, `x²=i`: both source roots are off the cut, but the result evaluates `√c` on the complex cut. |
| `γ>α` | `U=V=1−x²`, `W=2−x²`, `x=1/2`: the source is regular but the chart gap is zero. |
| `γ≠δ` | `U=1−x²`, `V=W=1+2x²`, `x=1/2`: the source is regular, but the formula divides by `γ−δ=0`. |
| `δ≥min(α,0)` | `U=4−x²`, `V=1+x²`, `W=1−2x²`, `x=1`: both radicals and the source are regular, but `1−n sin²(φ)=−1/2`. |
| `δ≤max(γ,0)` | `U=4−x²`, `V=1+x²`, `W=1+2x²`, `x²=−3/4`: both radicals and the source are regular, but `1−n sin²(φ)=−2`. |

For work 12516 with `(U,V,W)=(1+2x²,1+3x²,1+x²)`, the source is
`(6x⁴−x²+2−2/W)/(√U√V)`. With `Iⱼ=Int[x^j/(√U√V),x]`, the moment
steps give `I₂=(x√U/√V−(2 I₀+E)/3)/2` and
`I₄=(x√U√V−I₀−10 I₂)/18`, where `I₀=F`, `E=EllipticE[φ,3]`, and
`φ=arcsin(x/√V)`. If `P` is the pole primitive from the terminal, the
answer is `6 I₄−I₂+2 I₀−2 P`, with `P=(3 F−EllipticPi[2,φ,3])/2`.
The check differentiates the complete specialization in both fields;
it does not replay the released dispatcher on the symbolic row.

The released two-root Pi terminals must be tried first (notably §5
#17 and the equivalent pole residuals of #19).
`check_release_overlap.py` matches both the released #17 terminal and
`TwoBinomialFinitePole` on `1/((1+x²)√(1−x²)√(1+2x²))`, using both sets
of written guards. It verifies that the insertion anchors in the release
inventory are the refusal rules §5 #40 and §6 #20, not productive rules.
This is a static overlap check, not a run of Rubi downvalue dispatch.

## Finite-pole composition and the slope conic chart

`CubicHermiteReduction.lean` composes evaluated partial fractions and the
finite-pole recurrences for a squarefree cubic. The inputs are monic,
pairwise coprime factors and their multiplicities. No roots of a real
irreducible quadratic are introduced. The theorem leaves no branch-pole
term, a proper simple residual at each nonbranch factor, and a polynomial
part that the cubic recurrence reduces to an affine one. This is a local
composition theorem given the factored denominator; it does not establish
that the written original-variable rules reach that normal form.

`QuadraticConicSlope.lean` proves the second rationalizing `Subst` rule:
`y=√(a+b*x²)+√b*x`, `X=(y−a/y)/(2√b)`. Its residual is the integral of
`X^m U(X)^(p+1/2) V(X)^q W(X)^r/(√b*y)` in the inner variable. It
follows the positive-intercept chart, so `a<0<b` is the additional real
case. The same substitution has its own principal-domain proof over ℂ.

- For `U=−1+2*x²`, `p=−3/2`, and `m=q=r=0`, the residual has rational
  primitive `−(y²+1)/(√2*(y²−1))`; the check includes both real components.
- Without `a!=0`, take `a=0`, `b=1`, `x=−1`: the source is regular but
  `y=0` and the residual denominator vanishes. Without `b>0`, take
  `a=2`, `b=−1`, `x=1`: the real source is regular but `√b` is undefined.
- For separate order witnesses take `U=−1+2*x²`, `V=1+x²`, `W=3+x²`
  at `x=1`, with baseline `m=q=r=0`, `p=−3/2`. Changing just one of
  `m,q,r` to `1/2` introduces a half-order at a simple zero of the
  corresponding rational factor after substitution. Changing just `p`
  by `1/3` introduces order `−4/3` at a double zero of `U(X)`.

### Rational boundary and real cubic terminal

`RationalGerm.lean` makes the algebraic boundary in the composed cubic
reduction explicit: its coefficient is a quotient of polynomials with
nonzero denominator at the evaluation point. The finite and polynomial
recurrences preserve this invariant, so the boundary cannot stand for an
unspecified primitive. The previous shared recurrence signatures remain
available.

`RealLegendreReduction.lean` completes that reduction **in** a regular
real Legendre chart, for a rational coefficient with split finite poles.
The residual polynomial gives `EllipticF` and `EllipticF−EllipticE`, and
only nonzero nonbranch residues give `EllipticPi`. Poles at `0`, `1`, and
`1/k` have zero simple residual, and the pole above infinity from the old
quartic is not identified with any of these unless it is actually a branch
point in the chart. This is a terminal after choosing the real chart; it
does not prove the written Rubi rules choose that chart or reach its input.

`RealCubicResiduals.lean` also transports the affine remainder and each
simple pole directly from the split cubic variable. On `(a,b)` the
coordinate is `(x−a)/(b−a)`, so a simple pole uses `EllipticPi` alone. On
`(c,∞)` it is `(x−c)/(x−b)`: a simple pole then has an `EllipticF`
correction, and the affine remainder produces a pole at `u=1`. That
pole is an algebraic term plus `EllipticF` and `EllipticE`, not a
third-kind term. The reflection lemmas give the signs for the two
negative-leading components. These are Toolkit formulas, not additional
Rubi rules.

### Fixed complex Legendre chart

`LegendreSplitHermite.lean` is the shared algebraic step for split
cubic denominators. `ComplexLegendreReduction.lean` uses the complex
head derivative laws separately. At a nonzero anchor `x`, the amplitude
uses the root `√x √(t/x)`, so this particular root need not exclude a
negative real `x`. The tests on `1−x`, `1−kx`, and on the potential
nonbranch Pi denominators remain. No Pi is evaluated for a zero residue.
The reduction and differentiation check includes a negative real anchor
with both sheets, one branch pole that disappears, and one nonbranch pole
that survives. It is not a chart-selection or re-centering proof.

### Monomial degree at infinity

`LowerMonomialDegree.lean` and `1.1.2.6.m` give the high-degree step in
`x`, leaving `p,q,r` unchanged. The boundary differentiates to the
source plus an explicit polynomial residual at monomial orders `m−6`,
`m−4`, and `m−2`. The rule requires `m≥6` so this step does not create a
pole at zero. It divides by `b*d*f*(m+1+2*(p+q+r))`; the finite-pole
recurrences do not divide by this order sum.

- For work 12804 (`m=6, p=q=r=−1/2`) with intercepts `1,1,1` and
  slopes `1,2,3`, the boundary is `x*√(UVW)/24` and the residual is
  `−(J₀+12J₂+33J₄)/24`, where `Jⱼ=Int[x^j/(√U√V√W),x]`. This is the
  first reduction only; the quartic-weight child is covered by the bridge below.
- Without `m≥6`, that same radical example at `m=4` produces a nonzero
  `x^(-2)` residual. In this case the zero-pole rule returns the
  original quartic-weight integral as a child, creating a cycle.
- Without the slope-product guard, put `b=0`, keeping the other
  parameters of the `m=6` example. The source is regular at `x=1`, but
  the formula divides by zero because the leading degree has dropped.
- Without the order-sum guard, use `m=6`, `p=−5/2`, `q=−1/2`,
  `r=−1/2` with the original intercepts and slopes. At `x=1` the
  integrand is regular but the top derivative coefficient vanishes.
  This is not a valid lowering step at infinity.

`ThreeBinomialFourthMoment.lean` and `1.1.2.6.m` supply the quartic
bridge. With `Y=√U√V√W`, the derivative of `xY/W` has numerator
`x²(bV+dU)+eUV/W` over `Y`. Multiply by `f`, then split off
`2bdf*x⁴`. What remains is the affine weight
`ebc + (f(bc+ad)+ebd)x²` and `e(af−be)` times `V/W`. The first weight
uses Rubi's `ExpandIntegrand`; the latter is precisely the written
second-kind residual. There is no return to a negative monomial order.
The sole divisor test is needed: changing any one of the three slopes
to zero separately in the example above leaves a regular source at
`x=1` but makes the divisor zero.

For the same specialization of 12804 the bridge gives
`J₄=xY/(4W)−(J₀+11J₂+2L)/12` with `L=Int[V/(WY),x]`. The first-kind,
third-kind above infinity, and second-kind rules give respectively
`F/√2`, `(Π−F)/(3√2)`, and `E/√2`, with common amplitude
`asin(√2*x/√(1+3x²))`, elliptic parameter `1/2`, and characteristic
`3/2` for `Π`. Together with the degree-six rule this exercises each
primitive on both real sides and over ℂ. This is a differentiated
specialization, not evidence that the released dispatcher takes this
route on the symbolic work row.

### Transfer positive binomial orders before reducing the degree

`LowerUnweightedBinomialOrder.lean` and `LowerWeightedBinomialOrder.lean`
verify the two literal patterns: without an `x` factor, or with `x^m`.
The selected power `U^p` becomes `U^(p−1)` in both children; the
coefficients are `a,b` and the second child has an additional `x²`.
The other exponents do not change. Count these order shifts before
polynomial degree: `p≥1/2` ensures the new order is at least `−1/2`,
so neither child introduces a finite pole below the square-root kernel.
There is no parameter divisor. Without the order test, take `p=−1/2`
with `U=1+x²`, `V=1+2x²`, `W=1+3x²`. The source is regular at `x=1`,
but both children have the new pole order `−3/2` at the root of `U`,
so the transformation no longer has its stated reduction property.

For these same binomials, work 12339 starts with orders
`(3/2,−1/2,−1/2)`. Two levels of the transfer give `J₀+2J₂+J₄`.
The specialization of work 12783 with orders `(−1/2,−1/2,1/2)` and
`m=4` gives `J₄+3J₆`. The moment formulas above differentiate to the
transferred sources. A chosen binding with `U=W` in the weighted rule
selects the positive exponent for 12783. These are specialization
checks, not released-dispatch replay on the symbolic rows.

Work 12797 illustrates the additional interaction with a negative
monomial order and a reflected slope. With `U=1−x²`, `V=1+x²`, and
`W=1+3x²`, the transfer produces `J₋₂+3J₀` directly. The written zero-pole
step gives `J₋₂=−Y/x−J₂−6J₄`; its constant residual coefficient vanishes.
Here the quartic bridge gives `J₄=−xY/(2W)−(J₀+J₂)/6+2L/3`. The charts
have common amplitude `asin(2x/√W)`, parameter `1/2`, and characteristic
`3/4` for the infinity contribution. `check_monomial_degree.py` checks
the resulting primitive on both real sides of zero and off the real axis.

### Move monomial order toward zero at a binomial pole

`LowerWeightAtBinomialPole.lean` and `RaiseWeightAtBinomialPole.lean`
prove both `1.1.2.6.m` steps. With `U=a+b*x²` the identity comes from
`b*x²=U−a` for `m≥2`, and from `a=U−b*x²` for `m≤−2`. One child
raises the selected binomial exponent by one without increasing the
absolute monomial order. The other leaves that exponent unchanged and
moves the monomial order two units toward zero. The other two binomial
orders are unchanged. At `p=−1` the raised factor disappears entirely.
After the pole-raising phase, the unweighted, lower-pole, and moment
residuals go to their respective rules.

The positive-order divisor test is necessary: let `b=0,a=1,m=2`,
where the source at `x=1` is regular for two positive radicands but the
formula divides by zero. For the negative-order divisor test take
`a=0,b=1,m=−2` instead. Dropping either monomial-order test allows `m=0`,
where the corresponding identity increases the absolute order of the
same-pole child. Dropping `p≤−1` admits `p=−1/2` for `a=b=1`; after
raising it to `1/2`, transferring the positive order into the weight
returns the original reciprocal-radical moment as a child. The two
steps would no longer decrease a common measure.

For work 12516 take `U=1+x²,V=1−x²,W=1+2x²` with the latter two powers
`1/2`. The rule gives `Int[√V√W,x]−Int[√V√W/U,x]` at `m=2`. For work
12633 take the same binomials, the latter powers `−1/2`, and `m=−6`.
Three steps give `K₋₆−K₋₄+K₋₂−P₀`, where `Kⱼ=Int[x^j/(√V√W),x]`
and `P₀=Int[1/(U√V√W),x]`. The moment identities used in the check
are the specializations of released §1.1.2.4 rules 47 and 48; the
zeroth and second moments use the released two-root arcsine chart.
`P₀` has its pole slope strictly between the radical slopes and uses
the finite-pole terminal.

For work 12814 and 12816 use radical slopes `(-1,1,3)` and unit
intercepts, with `U` in the pole rules bound to `1+3*x²`. Write
`S=Int[1/((1+3*x²)*Y),x]` and `Jⱼ=Int[x^j/Y,x]`, where `Y` is the
product of the three roots. The first step gives `(J₀−S)/3` and
`J₋₂−3S`, respectively. `S` is the first/second-kind split and `J₋₂`
is the zero-pole and quartic bridge already checked above. The test
reads the written pole rules, checks the indicated bindings and
residuals, and differentiates the specialized results. It does not
establish released dispatcher precedence on the symbolic rows.

### Collect coincident binomial roots

`CollectUnweightedBinomialPole.lean` and `CollectWeightedBinomialPole.lean`
write the proportional-factor normalization for the two literal input
patterns, with and without `x^m`. If `b*c−a*d=0` and `d!=0`, then
`U=(b/d)*V`. The step extracts `(b/d)^p` and raises the order on `V`
from `q` to `q+p`, removing `U`. This uses either integral `p` or a
positive real scale `b/d`; the latter preserves the real power domain
and the complex slit. `ProportionalPowers.lean` proves the domain and
value identities separately over the two fields. No test on the signs
or integrality of `q` and `r` is needed. The right-hand side contains
one fewer binomial factor. These rules address a case where the
finite-pole recurrences' root-separation divisors vanish.

- Dropping `d!=0` admits `U=2,V=3` with both slopes zero. The source can
  be regular (take `p=−1` and `q=−1/2`), but `b/d` is undefined.
- Dropping proportionality admits `U=2+x²,V=1+x²`. At `x=1` and
  `p=−1`, the claimed replacement of `U^p` is `1/2` instead of `1/3`.
- Dropping the branch guard allows `V=i`, `b/d=−1+i`, and `p=1/2`.
  The complex values of `U=−1−i`, `V`, and the ratio are all off the
  cut, but splitting the principal root would negate it. These are
  values at `x=1` of the proportional binomials `(-1−i)x²` and `i*x²`.

For work 12353, take the binomials of orders `−3/2,−1/2,−1/2` to be
`3+6x²`, `2+4x²`, and `1−x²`, respectively. The first two aggregate
at order `−2`, with coefficient `(3/2)^(−3/2)`. In work 12516 take
the pole binomial to be `2−2x²` and the radical binomials to be
`1−x²` and `1+2x²`. The weighted rule gives coefficient `1/2` and
orders `−1/2,1/2`. The test checks both literal bindings and the
derivatives of a rationalized and an elliptic primitive, respectively.
It also exercises the integral-order alternative with a negative
scale. This establishes the two normalizations and their guard
witnesses, not full released-rule precedence for coincident factors.

### Literal unweighted single-radical rules

`UnweightedQuadraticConic.lean` and `UnweightedQuadraticConicSlope.lean`
state the two B4 substitutions directly for `U^p V^q W^r`, with no
monomial to bind or integer test on a dummy exponent. In `1.1.2.5.m`
these are fallbacks after released rules, before the new positive-order
transfer. The positive-intercept chart is tried first. Both residuals
contain zero radicals: `2*U(X)^(p+1/2)*V(X)^q*W(X)^r/D` and
`U(X)^(p+1/2)*V(X)^q*W(X)^r/(sqrt(b)*y)`, respectively. The same formulas
cover fewer binomials via the optional factors.

`check_unweighted_conic.py` checks both substitutions on specializations
of work 12151, 12186, 12229, and 12253, using `V=1+x²` and `W=3+2x²`.
For `U=4+x²` it checks the intercept chart at a point with `x=0` as well
as a nonzero point; for `U=−1+4x²` it checks both real components of
`U>0`. It checks the rational pullbacks exactly, not dispatcher replay.

For the intercept guard, keep the other tests and take `U=−1+4x²`
near `x=1`; the real integrand is regular but the intercept chart uses
`sqrt(−1)`. For the two slope guards use the separate counterexamples
above (`a=0,b=1,x=−1` and `a=2,b=−1,x=1`). For either unweighted rule,
start with `p=−3/2,q=r=−2` in its displayed work specialization. Adding
`1/3` to `p` leaves a nonintegral order at a double zero of `U(X)`;
adding `1/2` to `q` or to `r` separately leaves a nonintegral order at
a simple zero of `V(X)` or `W(X)`. Those zeros are distinct from each
other and from the zeros of `U(X)`. As in the weighted rules, the order
guards ensure the rational terminal applies; the substitution identity
alone need not fail when a guard is removed.

### Composed real split-cubic terminal

`RealSplitCubicIntegral.lean` now composes the finite-pole and polynomial
Hermite proofs with the real elliptic primitive. The input is a normalized
split cubic `q*(t−a)*(t−b)*(t−c)` with `a<b<c`, either nonzero sheet,
and any rational coefficient whose supplied distinct denominator roots
are real. The theorem proves squarefreeness from the strict order and
separates branch from nonbranch factors in the reduction. Branch residues
are zero and are omitted from the terminal. Each proper linear residue
contributes one constant numerator; the sum of those constants for each
root is carried into its simple pole.

For positive `q` the bounded component has squared sine `(t−a)/(b−a)`;
the upper unbounded component uses `(t−c)/(t−b)`. For negative `q` the
same two sign cases are reflected, including the pole locations and their
residue signs. The affine term in the reciprocal chart contributes a
branch pole at squared sine `1` and is evaluated by F, E and an algebraic
term, not Π. Nonbranch poles give Π (and a first-kind correction in the
reciprocal chart). `check_real_split_cubic.py` differentiates formulas
with affine and polar terms and an algebraic boundary on all four sign
components, for both sheets.

This connects B2 to B3 after split-cubic normalization. It is a toolkit
theorem, not an additional Rubi rule, not a proof that every original
binomial reaches that normalization through the written rules, and not
a complex re-centering construction.

### Composed real split-quartic terminal

`ReciprocalRational.lean` transports a polynomial over arbitrary distinct
real linear poles (the identity itself works over any field). For the
move `v=1/(t−s)`, the old center factor is deleted, the other finite
poles move injectively, and the new zero factor accounts for the old
infinity. Homogenizing the numerator and keeping the full denominator
power at zero permits a pole there when the numerator degree exceeds
the sum of the original denominator orders. No new denominator vanishes
at the transported regular point.

`RealSplitQuarticIntegral.lean` applies this identity at the reciprocal
of the least branch. It transports both the differential and the original
sheet, `Z(v)=v² Y(s+1/v)`, and invokes the proved real split-cubic
reduction and elliptic terminal. This supplies the real B2/B3 primitive
for regular **normalized** split quartics. It does not introduce a new
head, a dispatch routine, or a complex re-centering construction.
`check_real_split_quartic.py` checks the rational transport exactly with
and without a pole at zero and differentiates the complete chart formula
on both sheets of each resulting real cubic sign chart. Its derivative
example has a branch pole in the rational input and a surviving simple
pole at the old infinity.

### Pullback to the original real three-binomial integrand

`RealThreeBinomialEven.lean` now proves B1–B3 together for even integer
monomial order and three nonintegral half-orders at a nonzero regular
real point, with three distinct, nonzero binomial roots. It sorts the
four branch locations (including zero), constructs the split rational
coefficient from the integer powers, and uses the sign-specific quartic
terminal. The returned primitive is in the original variable `x`.
The signed sheet at `t=x²` is `x` times the product of the three original
positive roots; using `sqrt(x²)` without this sign would negate the
answer for negative `x`. No assumptions on the individual intercept or
slope signs are needed beyond those implied by distinct regular roots.
The theorem does not claim coverage at `x=0`, collisions, or a missing
root; nor does it register the toolkit construction as a Rubi rule.

For work 12791, specialize to `U=x²−1`, `V=x²−4`, `W=9−x²`. The real
intervals are `−3<x<−2` and `2<x<3`. After the square substitution and
`v=1/x²`, the cubic is `Q=36*(v−1/9)*(v−1/4)*(v−1)` and the rational
coefficient is `(9−1/v)²`, with the reciprocal orientation reversed.
The algebraic boundary in the cubic variable is `Z/v`, where `Z²=Q`
on the signed sheet. The residual is `81−18*v−11/v`, so the bounded
formula uses F and E, plus Π for the pole at `0`. Its squared sine is
`(v−1/9)/(1/4−1/9)`, its elliptic parameter is `5/32`, and its Π
characteristic is `−5/4`. The original primitive is minus one half
of the sum of the boundary and the cubic terminal. The check verifies
the Hermite identity exactly and differentiates the full primitive at
three points on each interval.

### Original-variable real cubic cases

`RealBinomialCubic.lean` connects B1–B3 in the other two distinct-root
elliptic cases: even integral weight with two half-order factors and an
integer-order factor, and odd integral weight with three half-order
factors. The cubic amplitude is chosen from the sorted real branches;
the sign of `x` is carried in the even sheet, while the odd sheet uses
only the three original roots. A nonnegative odd weight can be evaluated
at `x=0` if the radicals are regular. In the even case the integral-order
binomial need not be nonzero when its exponent is nonnegative: the
Hermite input includes only actual denominator factors. A pole from a
negative odd weight is retained if it is nonbranch.

For work 12516 with `U=x²−1`, `V=9−x²`, `W=1+x²`, the square
substitution gives the cubic `P(t)=−t(t−1)(t−9)` and coefficient
`t(t−1)(9−t)/(1+t)`. The boundary is `2Y/3` in the cubic variable and
the residual is `13t/3−17+20/(1+t)`. The reflected bounded chart uses
`u=(9−t)/8`, parameter `8/9`, and characteristic `4/5` for the pole
at `t=−1`. The cubic primitive is composed with `x²` and divided by two
using the sheet with `Y(x²)=x√U√V`. The test checks the exact split, both
real intervals, a regular odd-weight primitive at zero, and the odd
simple pole at `t=0` when it is nonbranch.

These are real toolkit coverage results on the stated loci. Even weight
at `x=0`, degenerate roots, the written-rule dispatch proof, and the
complex coverage obligations are separate.

### Complex split cubic and quartic on a fixed chart

`ComplexSplitCubicIntegral.lean` transports the entire rational coefficient
by `u=(t−a)/(b−a)` and rescales the original sheet by a constant whose
square is `q*(b−a)^2*(c−a)`. It composes the complex Hermite reduction
with the F, E and Π terminal and pulls the derivative back to `t`.
Branch poles are removed before the elliptic terminal. The regular
amplitude and the potential nonbranch poles have explicit slit tests.

`ComplexSplitQuarticIntegral.lean` first moves a specified branch `s`
to infinity by `v=1/(t−s)`. It preserves the signed sheet via
`Z(v)=v²Y(s+1/v)`, transports the rational coefficient including its
possible old-infinity pole, and composes with the fixed complex cubic
chart. The reciprocal map contributes the minus sign in the primitive.
The chart ordering need not be real. Neither result selects a chart
or uses complex re-centering; neither adds a Rubi dispatch rule.

`check_complex_split_quartic.py` specializes work 12791 as in the real
check. It verifies the transported polynomial exactly and checks the
full primitive at two nonreal points on both local sheets. The test
uses the old-infinity Π contribution, not just the F/E terms.

### Original-variable complex quartic case

`ComplexThreeBinomials.lean` connects the fixed complex quartic chart
to the original three half-order binomials and an even integer monomial
weight away from zero. It uses `x₀*Sqrt[t/x₀²]` in the normalized sheet,
which is analytic at `t=x₀²` even when `x₀²` is negative real. Each source
binomial retains its own principal root. After moving zero to infinity,
the three binomial poles are branch poles. The only possible third-kind
term comes from the old infinity; its slit argument simplifies exactly
to `ρ₀/x₀²` for the specified root order.

The complex chart check also rotates the worked specialization to a
purely imaginary regular point. Both sheets check there. Three exact
fixtures isolate the three chart cuts on regular source data; they are
counterexamples to dropping a cut check on that fixed ordering, not
counterexamples to other chart orderings. This theorem does not claim
coverage at zero, joint chart selection, or a written Rubi dispatcher.

The same file now proves the odd-weight three-half-order case using an
ordered affine complex cubic. The monomial pole is included only for
negative normalized order; its third-kind slit argument is `x₀²/ρ₀`.
When the order is nonnegative, the formula also differentiates at a
regular `x₀=0`. `check_complex_binomial_odd.py` verifies the normalized
curve and simple-pole coefficient exactly, and checks the derivative
at zero and at two genuinely complex points, on both local sheets.

The two-half-order, even-weight case in `ComplexThreeBinomials.lean`
uses the affine cubic with zero as its first branch. It does not require
the third binomial to be nonzero at a nonnegative integer order. In the
negative case, its pole at `ρ₃` is retained and the third-kind slit
argument is `1−x₀²/ρ₃`. `check_complex_binomial_even.py` verifies the
curve transport and the full Hermite split of work 12516 exactly, and
differentiates the complete formula at two nonreal points on both sheets.
It also checks the regular numerator zero at `x=i` on both sheets for a
nonnegative third order.

### Composed rational and conic B4

`RationalIntegral.lean` proves the rational terminal for arbitrary
polynomial numerators and denominators at each point where the
denominator is nonzero. The proof groups monic irreducible factors by
multiplicity, uses partial fractions, and sums the elementary primitives.
Over the reals an irreducible quadratic is kept whole at every order;
its simple term uses real log and arctangent. Over the complexes the
linear poles have logarithms whose arguments are one at the anchor.

`ConicIntegral.lean` composes this terminal with the secant coordinate
for a squarefree linear or quadratic radicand. It chooses a distinct
anchor on the neighboring sheet and proves the inverse denominator
nonzero at the evaluation point. The transported rational coefficient
is regular there. Neither theorem registers a new Rubi head or rule.

`check_conic_rational_integral.py` tests `(t+2)/((t²+4/3)²√(1+t²))`
with the secant through `(0,1)`. The rational coefficient has two
repeated, irreducible real quadratics. The test differentiates the
rational and composed primitives at two real and two complex points,
with whole quadratics in the real formula and based logs in the complex
formula.

### B1/B4 after a radical-root collision

`SquarefreeSheet.lean` extracts even multiplicities from a nonzero
polynomial radicand over the ground field. The square part is monic,
and the squarefree part retains the leading coefficient. The local
sheet is divided by the square factor; this division introduces no
zero denominator at a point where the original sheet was nonzero.

`LowDegreeIntegral.lean` applies B4 after this extraction whenever the
remaining degree is at most two. If the remainder is constant, the
removed square factor stays in the rational denominator. Otherwise
squarefreeness supplies the nonzero conic discriminant. The real and
complex square-pullback corollaries return a primitive in the original
variable, including regular odd weights at zero. The rational-germ
power lemma allows zeros of nonnegative integer-order numerator factors.
This does not add a dispatch rule for arbitrary radicand factorizations.

`check_coincident_radicals.py` checks the collision of `1+x²` and
`4+4x²` with a third half-order factor `9−x²` and weight `x²`. It
verifies the quartic-to-conic square extraction and the rational secant
split exactly, then differentiates the primitive on both real intervals
and at two nonreal points.

The degree-six proportional case is in [local coverage](local-coverage.md).

### Joining real primitives at zero

`RealPrimitiveGluing.lean` proves that two punctured real primitives with
finite one-sided limits give a single differentiable primitive at their
joining point after subtracting those limits, provided the source is
continuous there. A jump in the source invalidates this construction:
for `source(x) = sign(x)`, the joined primitive `|x|` has no derivative
at zero. This lemma does not register a Rubi head or assert that every
chart expression has the required finite limits.

The collision check also joins the two real formulas at zero. The secant
coordinate has opposite infinite limits, so the two arctangent expressions
have opposite additive constants. After subtracting them, complementary
arctangents give a regular expression whose derivative the check evaluates
at zero.

### Uniform reduction and real anchors

The Hermite reductions now select the algebraic correction and residual
coefficients before choosing an evaluation point or a local sheet. The
partial-fraction witnesses come from a polynomial identity, so evaluating
at different regular points does not change them. The finite-pole
recurrences still keep an irreducible real quadratic whole.

For a real split cubic, the Legendre scale is the sign of the oriented
sheet divided by the square root of the positive chart constant. Thus a
single anchored formula differentiates throughout the same sign component
where its poles are regular. The real gluing theorem now obtains the
one-sided constants from the bounded derivative of a continuous source;
it no longer needs an independent limit calculation for each chart.
`check_real_split_cubic.py` checks fixed anchors on all four real
components and both sheets, and a signed square pullback at zero. The
fixed-anchor and gluing results are toolkit lemmas, not additional Rubi
rules.

### Real square-chart endpoints

`real_two_radical_even_at_zero` in `RealBinomialCubic.lean` and
`real_three_binomial_even_at_zero` in `RealThreeBinomialEven.lean` concern distinct
nonzero binomial roots, positive intercepts of the fractional factors,
and nonnegative even monomial order. They prove the derivative on a whole
neighborhood of `x=0`, not just at the join. The positive `t=x²` primitive
has a fixed anchor; its two signed pullbacks have opposite orientations.
`RealSquareEndpoint.lean` matches their constants without differentiating
a principal square root at zero. In the quartic case the rational transport
and Hermite coefficients are fixed even if the least root is zero and the
reciprocal chart goes to infinity as `x → 0`.

The cubic Python check includes a genuine third-kind term at the endpoint;
the quartic check includes a least root of zero and compares a stable
complementary-amplitude evaluation with the fixed-anchor formula. Each
checks both sides and the derivative at zero. These are real coverage
lemmas, not changes to the written rules or complex chart selection.

The collision test is now sufficient to select B4 in the toolkit. In
`SquarefreeSheet.lean`, two equal labeled roots of a split radicand make
its polynomial non-squarefree, including when one root is the monomial
root at zero. For degree at most four, non-squarefreeness forces at least
two degrees into the removed square, so the remaining curve is rational
or conic. The real and complex collision pullbacks in
`LowDegreeIntegral.lean` no longer require the caller to supply the square
factor or prove a bound on the reduced degree. They apply on the regular
source sheet, not at a point where the sheet itself vanishes.

### Coincident rational factors on a squarefree cubic

A rational factor meeting a branch does not force conic reduction. The
branch polynomial stays squarefree. `split_collected_zpow_polynomial`
collects the signed orders at each distinct location before building the
numerator and the pole list. It keeps the source nonvanishing tests for
negative orders even when their net order cancels, while allowing zeros
of factors that occur only in the numerator. The real and complex
proofs in `CollectedCubicIntegral.lean` use that pole list with the
existing cubic terminals.

The original-variable even-weight two-radical theorems now require only
the three branch roots to be distinct. Their third binomial may meet one
of those roots. The real odd-weight three-radical theorem likewise lets
the weight's root meet a branch. The real and complex even-weight tests
check `U=1+x²`, `V=4+x²`, `W=2U` at orders `1/2,-1/2,-2`:
the common coefficient location has net order `-1`, which reduces as a
branch pole and contributes no `EllipticPi`. This adds no dispatch rule
and does not change complex chart selection.

### Composed B5 and the released terminal

`WeightedRationalIntegral.lean` now proves the local primitive for any
finite product of quadratic binomials of integral order times a
nonintegral scaled monomial. Constant factors are extracted, equal
locations are collected with signed orders, and partial fractions in
`x²` leave polynomial terms, a possible zero pole, and poles elsewhere.
The polynomial and zero-pole terms use the shifted monomial formula.
The nonzero poles are evaluated using the two proved hypergeometric
arguments. The real and complex theorems instantiate the corresponding
registered head; neither factors the symbolic monomial power.

On the direct chart the formula is exactly the terminal already in
released §1.1.2.2, rule 39, for negative integral binomial order.
`weighted_quadratic_released_direct` verifies its shifted-power form.
There is no reason to insert a second copy of that rule. The reciprocal
formula certifies domain coverage in the toolkit when the direct argument
is on the cut, but this does not establish a Rubi dispatch test that can
choose it for a held integration variable. For example, with `g=2`,
`m=1/2` and `a=1,b=-1`, regular real points `x=1/2` and `x=3/2` give
opposite chart choices for the same parameters. The distinction cannot
be decided by a test involving just those parameters.

`check_weighted_poles.py` checks the three work-row splits and both
terminals, plus a constant factor and a zero pole alongside a repeated
nonzero pole. It also compares the released shifted-power expression to
the direct chart on real and complex inputs. These checks do not replay
released dispatch.

### Original-variable rational and conic cases

`BinomialLowDegree.lean` supplies separate real and complex proofs for
an integral monomial weight times quadratic binomials of integral or
half-integral order. It builds the regular rational coefficient and
multiplies the original local roots without taking a new principal root
of the product. With at most one nonconstant fractional factor the
radicand has degree at most two. A repeated radicand of degree at most
four takes the same B4 path after square extraction. Both cases can use
the original variable, so a regular origin need not be glued across a
square-map endpoint. The theorem assumes the half-order bases are on
their real positive or complex principal domains; it does not extend
a fractional base through its zero.

The collision check now also differentiates the rational primitive for
`1/(sqrt(1+x²) sqrt(4+4x²) (1+2x²))` at zero and tests the conic with a
negative intercept, a constant radical, and an integer numerator shift.
These are coverage lemmas for the rational/conic terminal, not additional
Rubi patterns.

### Zero-intercept half-orders

`HalfMonomial.lean` proves separate real and complex normalizations at
regular points of `b*x²`. Set `s=√(b*x₀²)/x₀` on the source sheet. Near
`x₀`, `s²=b`, `√(b*x²)=s*x`, and `(b*x²)^(j+1/2)` becomes the integer
monomial `x^(2j+1)` times `b^(j+1)/s`. The coefficient must retain the
sign on the reals (`b=4`, `x₀=±1` gives opposite slopes). Over the
complexes the base can be off the cut even when the slope is on it
(`b=−4`, `x₀=1+2i`); taking a principal power of the slope is not the
normalization. The collision script checks both real signs and two
complex phases, including the reciprocal monomial's logarithm. This
covers local collection, not dispatch.

`real_half_monomial_join` uses fixed coefficients of opposite signs on
the two real half-lines and matches the one-sided integration constants
whenever the original source extends continuously to zero. This also
allows cancellation of apparent poles: `x²(1+x²)/√(4x²)` extends as
`|x|(1+x²)/2`. Its joined primitive is the signed version of
`x²/4+x⁴/8` and is differentiable at zero. Continuity cannot simply be
omitted: `x/√(4x²)` has two different one-sided derivative targets, so no
choice of constants makes the corresponding primitives differentiable
at zero.

### Complex signed endpoint kernels in a fixed chart

`LegendreComplex.lean` now proves the first-, second-, and third-kind
residual derivatives after the fixed pullback `u=w²`, with amplitude
`ArcSin[w]`. The derivatives have denominator
`√(1−w²)√(1−k w²)` and are valid also at `w=0`. Summation leaves out
zero pole coefficients before evaluating Π or requiring its domain.
The endpoint fixture checks an exact Hermite subtraction at `u=1` and
then differentiates the algebraic boundary plus all three elliptic
terms at zero and at two nonreal points. `ComplexLegendreEndpoint.lean` now includes the general algebraic
boundary at zero as well. The uniform Hermite proof shows that `B` is a
regular rational germ wherever its input denominator factors are
nonzero, without assuming that the sheet is nonzero there. The identity
for the boundary extends to `u=0`, giving derivative `B(0)/2` for
`B(w²) w √(1−w²)√(1−kw²)/2`. The same coefficients and signed amplitude work on a whole neighborhood:
all transformed slit arguments equal one at the endpoint, and the
nonzero points obey the Hermite derivative identity after the square
pullback. This completes the normalized endpoint primitive for every
rational coefficient regular in that chart. It does
not select a chart, re-center, or add a Rubi downvalue.

`ComplexThreeBinomials.lean` now pulls this fixed-chart primitive back to the
original variable for two half-order binomials with distinct nonzero roots
in `x²` and a nonnegative even monomial weight. Both half-order intercepts
must be on the slit plane. The remaining binomial has integral order; it
may be constant or share a root with either radical, and for negative order
its intercept must be nonzero. The proof collects coincident factors before
Hermite reduction, fixes the two square-root multipliers at `x = 0`, and
uses the signed amplitude `ArcSin[x/Sqrt[-a/b]]` throughout a neighborhood
of zero. It neither asserts that direct evaluation covers removable poles
of the input nor adds a Rubi downvalue.

The same endpoint now covers three half-orders with nonnegative even
weight. The fixed substitution `y=x/Sqrt[e+f*x²]` leaves intercepts `a,c`
and slopes `be−af,de−cf` for the other two radicals, with integral
coefficient `(1−fy²)^(-j−p−q−r−3)` when the source exponents are
`p+1/2,q+1/2,r+1/2`. The proof compares the principal roots at zero and
preserves their ratios on a neighborhood; it does not split a principal
root globally. In `check_complex_legendre.py`, the orders
`(1/2,−3/2,1/2)` and factors `1+x²,1+2x²,2+8x²` remove the branch pole
but retain the pole above infinity. The exact subtraction and derivative
at zero and at two nonreal points are checked. This is a coverage result
for the fixed chart, not a dispatch rule or re-centering construction.

### Real exterior third-kind moment

`ThreeBinomialExteriorPole` writes the `x²/(√U√V√W)` terminal when `a>0`,
`e<0` and `D=cf−ed>0`. The last test means `V` is positive at the
branch of `W`; it follows from regularity when `c≥0`, and for two negative
intercepts choose for `W` the larger of their two roots in `x²`. With
`L=f−eb/a`, regularity also implies `x≠0` and `f,L>0`. The result is
`−e/(f√a√D)` times `EllipticPi[L/f,ArcSin[√W/(√L x)],cL/D]`, signed by `x`.
There is no residual; the terminal follows the productive released rules.

The checks differentiate this on both components for `1+x²,2+4x²,−1+3x²`,
for work 12791's `9−x²,x²−1,x²−4`, and with `V=2x²` (zero parameter).
Removing `a>0` admits `a=−1` at `x=2`; removing `D>0` admits `V=2W`
there. Removing `e<0` admits `e=1` at `x=1/3`, with `w²=6`. Each source
is regular but the stated result is undefined. Letting `b=x` violates
`FreeQ` and gives a different derivative at `x=1`. The rule is real-only:
`a=c=f=1`, `e=b=−1`, `d=1`, `x=1+i` has regular complex roots but `L=0`.

The [ordered exterior chart](exterior-charts.md) also gives a written
third-kind moment terminal when all three intercepts are negative.
