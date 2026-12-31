# Original-variable and affine coverage

## Three half-orders with two proportional bases

`BinomialLowDegree.lean` also covers three half-order factors with two
proportional bases directly in the original variable, including regular
zero. If `V=k U`, the radicand `U V W` is `U² (k W)` even when it has
degree six. The proof divides the actual product of the three roots by
`U`; it does not replace `sqrt(V)` by `sqrt(k)*sqrt(U)` on a complex
branch. For `U=1+x²`, `V=4+4x²`, `W=9−x²` with weight `x²` and
all three orders `−1/2`, the original-variable rational chart
`v=x/sqrt(9−x²)` gives the coefficient
`(1/(1+v²)−1/(1+10v²))/2`. This is a B4 toolkit case, not an added Rubi
rule.

For odd weights, the same normalization is used after `t=x²`. An
at-most-quadratic radicand in `t`, or a collision in a cubic radicand,
gives B4 without a signed square root of `t` and without excluding a
regular origin. With one constant radical the check differentiates
`log(sqrt(1+x²)+sqrt(4+x²))/3`; for the proportional pair above with
weight `x`, it differentiates `−atanh(sqrt(9−x²)/sqrt(10))/(2 sqrt(10))`.

## Complex affine cubic

`ComplexCubicChartSelection.lean` chooses the branch nearest the regular
evaluation point as the zero of the chart. A point on the slit ray from
another branch would be nearer that branch than the chosen zero. Thus
both algebraic Legendre cuts are avoided. In particular, for a split
cubic with a polynomial coefficient or poles supported only at the
branches, the toolkit returns an algebraic boundary and an F/E primitive
at every regular point. `complex_three_binomial_nonnegative_odd_primitive`
pulls this result back to the original variable for arbitrary half-order
shifts, including regular zero. The same test
handles a nonbranch pole if the chosen zero is no farther from the
evaluation point than the pole. The derivative check also exercises the
branch permutation from `(1,2,4)` to `(2,1,4)` at `t=3`, with a pole
at branch `1`: the first ordering fails a slit test and the second needs
only F/E.

`complex_split_cubic_joint_affine_primitive` handles nonbranch poles when
at least one zero branch passes all their slit tests. The nearest such
branch also passes the algebraic tests: an obstructing branch would be
closer on the segment toward the evaluation point, and all pole tests
remain valid along that segment. For roots `(-1/4,-2,4)`, a pole at zero,
and `t=1`, the nearest branch `-1/4` fails its pole test, but `A=4` gives
the three slit arguments `5/17`, `1/2`, and `1/4`.

A compatible branch need not exist. For the odd-weight source
`1/(x sqrt(1−x²) sqrt(2−x²) sqrt(4−x²))` at `x=i`, all original bases
are positive and `x` is nonzero. In `t=x²`, the simple pole at zero is
between the evaluation point `t=−1` and every candidate zero branch
`A∈{1,2,4}`. The third-kind slit argument is `−1/A` for every ordering.
The cut failure is for these affine charts, not for all possible
elliptic representations. No re-centering is used here.

If the monomial pole instead meets a branch, `ComplexThreeBinomials.lean`
collects the orders and removes the branch pole in the Hermite step.
For `1/(x sqrt(x²) sqrt(1+x²) sqrt(4+x²))`, the cubic is
`P=t(t+1)(t+4)` and the normalized coefficient is `1/t`. With `Y²=P`,
`d(Y/t)=(t/2−2/t) dt/Y`, leaving only the second-kind coefficient `t/4`
after subtracting the boundary `−Y/(2t)`. The odd-weight check verifies
the exact split and differentiates the result on both local sheets.

## Cubic residual of the released zero-intercept rule

Released §1.1.2.6 rule 2 already collects a factor `(f*x²)^r` into the
monomial through a locally constant ratio. No duplicate rule is added.
`ZeroInterceptBinomialCubic.lean` proves separately over ℝ and ℂ that for
odd integral source weight and one zero-intercept half-order, the
remaining two distinct nonzero radical roots and the monomial root form
a split cubic. The original root fixes the multiplier before the
pullback. The real primitive uses the ordered real cubic charts. The
complex one uses the nearest affine branch in
`complex_two_radical_even_branch_poles`; the monomial pole, when it
survives in the coefficient, is at a branch and does not require Π.

The derivative regression in `check_complex_binomial_even.py` verifies
weight `−1` and zero-intercept order `−1/2` at opposite real and imaginary
anchors. The real anchors use `U=x²−1,V=x²−4,W=x²`; the imaginary anchors
use `U=1−x²,V=4−x²,W=−x²`. All three source bases are positive at each
anchor, even though `x²` is on the cut at the imaginary anchors. This
proof concerns regular nonzero source points, not gluing through zero.

Even source weights instead become odd after the same collection. The
substitution `t=x²` then leaves two affine radicals and B4 applies
without requiring distinct roots or nonzero slopes. For example, weight
`2` and factors `1+s*x²,4+s*x²,s*x²`, all of order `−1/2`, give the
primitive `x₀/(s sqrt(s*x₀²)) log(sqrt(1+s*x²)+sqrt(4+s*x²))` on the
local source sheet. The check uses `s=1` for two opposite real anchors
and `s=−1` for two opposite imaginary anchors. This is a proof of the
residual after released collection, not a second dispatch rule.

### Joining a signed conic at zero

`RationalIntegral.lean` now constructs one rational primitive on a
neighborhood: the real factors stay whole, and each complex logarithm
keeps its anchor. `ConicIntegral.lean` uses that stronger result to fix
one secant on a neighborhood, rather than choosing it point by point.
`RealConicEndpoint.lean` uses that secant for both signed square
pullbacks and proves they join when the original source extends
continuously. This lemma takes the rational coefficient of the collected
source as input; it does not assert continuity for every source order.
The conic check differentiates the same based complex formula at nearby
nonreal points, and checks the joined real formula for
`|x|/(sqrt(1+x²) sqrt(4+x²))` on both sides and at zero.

`ZeroInterceptBinomialEndpoint.lean` applies the join to the original
three-binomial integrand. With even weight `2j`, zero-intercept order
`r+1/2`, and `j+r ≥ 0`, the source extends with value zero. After signed
collection the rational coefficient is `t^(j+r) (a+bt)^(p+1)
(c+dt)^(q+1)`. When `ad=bc`, the two radicals are proportional and the
proof instead integrates a rational function, including when both are
constant. When `ad≠bc`, the conic is nonsingular, including when just one
slope vanishes. With weight zero and order `−1/2` for the zero-intercept
factor the source instead grows like `1/|x|`; the extension is not regular.

For odd weight `2j+1`, distinct remaining nonzero roots give a cubic
after collection. If `j+r+1 > 0`, the multiplier `sign(x)` times the
collected even power still extends continuously through zero. The proof
joins opposite signs of one anchored cubic primitive. The cubic reduction
now omits order-zero denominator labels before constructing the pole sum,
so the unused fourth label does not introduce a third-kind term. The
signed cubic check verifies an exact second-kind reduction and its joined
derivative. At `j+r+1=0`, the same two signs give opposite nonzero source
limits, so the continuity requirement cannot be omitted.

The real endpoint theorem now combines both parities: under positive
remaining intercepts and `f>0`, the condition is `m+2r+1>0`. For odd `m`,
proportional remaining factors reduce to rational integration in `x`;
one constant factor leaves a conic in `x`. These alternatives use the
same sign join as the distinct-root cubic. The endpoint check also
verifies both elementary alternatives at zero and on both half-lines.

## Reciprocal cubic without a pole at old infinity

`ReciprocalRational.lean` now cancels common powers of the reciprocal
coordinate before Hermite reduction. For numerator degree `d` and total
denominator order `n`, the only possible new order is `max(d−n,0)`.
`ComplexSplitQuarticIntegral.lean` omits the corresponding location if
`d≤n` and all old poles are at branches. The nearest-branch affine chart
then needs only F/E. No re-centering or new dispatch rule is involved.

In the original three-binomial variable, this covers all even weights
`2j` with `j+Σ(pᵢ+1)≤0` at regular nonzero points with distinct nonzero
radical roots. For example, with bases `1−x²,4−x²,9−x²` all are positive
at `x=±i`, yet every old-infinity third-kind cut test fails. A coefficient
`1` or `(1−t)/(t(4−t))` is bounded at infinity, and the reduced chart at
those points needs no such test. The latter example checks cancellation
of a power that would otherwise appear in the reciprocal denominator.

## Affine selection with a surviving third-kind pole

`ComplexThreeBinomialAffine.lean` pulls the joint chart theorem back to
odd and even source powers. In the odd case only a retained monomial
pole at zero, distinct from the branches, needs a compatible branch.
For even weight the initial reciprocal substitution is fixed at zero.
The quartic theorem transports all pole orders, including the possible
pole at old infinity, and tests compatibility with that pole at `v=0`.
For example, at `x²=1` the roots `(-4,1/4,1/8)` give reciprocal branches
`(-1/4,4,8)`. The nearest one `-1/4` fails the pole test; choosing `4`
passes it. The check uses rational coefficient `x²`, which becomes
`1/v` and really requires the third kind. Neither result re-centers a
chart, changes the source sheet, or adds a Rubi downvalue.

For two half-orders and even weight, the same theorem selects an affine
ordering when the integer-order binomial supplies a compatible pole.
With branches `0,-1/4,4`, pole `1/2` and `t=1`, branch `0` is nearest
but fails its pole test, while branch `4` gives positive slit arguments
`1/4`, `5/17`, and `1/7`. The check differentiates the resulting Π
primitive for both source signs and both sheets.

## Real origin with two radicals and an integral factor

`real_two_radical_even_at_zero` now requires distinct cubic branches, not
distinct rational-factor locations. It collects signed orders before
selecting the right-hand cubic primitive and joining its signed pullbacks.
For `U=1+x²`, `V=4+x²`, `W=2U`, and orders `(1/2,−1/2,−2)`, the
coincident locations leave a branch pole, so the primitive at the origin
needs only F/E and the algebraic boundary. The check also uses `W=x²`
with positive integral order: its zero is a numerator zero, not a new
pole. Both examples differentiate at zero and on either side.

## One complex re-centering at regular points

`ComplexRecenteredCubic.lean` gives an anchored primitive for a split
squarefree cubic on any continuous local sheet with nonzero sheet value,
for a rational coefficient regular at the anchor. It does not require a
principal-cut test on the original chart or at any original pole. The
secant through the source point and a chosen branch supplies the center.
If that secant is tangent at the source point, a second *candidate
branch* is used before translation; the proof excludes simultaneous
failure. There is only one translation and no additional chart.

The translated sheet itself supplies the sign of the amplitude at the
branch. Under the inverse secant the coefficient splits into an even
rational germ and the translated sheet value times another rational
germ. Both are regular at the translated anchor: the conjugate
denominator product evaluates there to the square of the original
nonzero denominator. The even germ uses the signed endpoint F/E/Π
reduction, and the odd germ integrates rationally. The regularity
condition is substantive: a coefficient `1/(t−t₀)` on a nonzero sheet
at `t₀` gives a simple pole with nonzero residue.

`ComplexRecenteredQuartic.lean` keeps the reciprocal substitution fixed
at a branch before using the same cubic result. For instance, with
`x²=−1` and bases `1−x²,4−x²,9−x²`, the coefficient `x²` gives a genuine
pole at old infinity. Every old-infinity affine cut test fails, but the
coefficient is regular at the reciprocal anchor `−1` and re-centering
covers it. `ComplexRecenteredBinomials.lean` pulls the results back to
odd weight and three half-orders, and even weight with either two or
three half-orders. The existing signed endpoint proofs handle the
regular nonvanishing-base origin for even weight. These are coverage
lemmas only: they do not add a Rubi downvalue or a special-function head.

The result removes chart gaps on the regular split squarefree locus. It
does not prove that all cancellations at vanishing source bases, nor
all parameter configurations outside the released Rubi rule patterns,
are covered by dispatch. In particular it cannot be cited as a single
family-wide Rubi coverage theorem.

## Integral zero-intercept factor at a removable origin

`IntegralZeroInterceptEndpoint.lean` collects an integral factor
`(f*x²)^r` with the source monomial before testing the origin. For an
original nonzero binomial with negative exponent this requires `f≠0`;
there is no sign or slit test on `f`. The exponent of `x` becomes
`m+2r`. The separate real and complex endpoint proofs differentiate the
collected source on a whole neighborhood, and prove equality with the
old expression off zero. In the even case they reuse the signed cubic
endpoint for distinct nonconstant radicals. In the odd case,
`TwoRadicalOddEndpoint.lean` uses a fixed conic secant on the product of
the two original square-root sheets; one of the factors may be constant.
No Rubi downvalue or special-function head is added.

For `m=2`, `r=−1`, and remaining factors `1+x²` and `1+2x²` at orders
`−1/2`, the canceled derivative at zero is `1/f`, not zero. The test
checks the `EllipticF[ArcTan[x],−1]/f` formula in both fields. For `m=3`
it checks the corresponding elementary log primitive. For `m=0` the
same parameters yield a genuine order-two pole, so the collected
nonnegative-order test cannot be discarded.
