# Quadratic-order reductions and terminal charts

The written quadratic and logarithm are kept as in [the first rules](first-rules.md).
Q2 applies at `m=0` or `m=-1`. The two patterns are separate because a factor
`x^m` is absent at `m=0`; neither pattern reconstructs a missing factor.
The right-hand-side integrals remain in `x`. For `r=k-1/2`, positive integer
`k` steps to `k-1`, and negative integer `k` steps to `k+1`. Bare children are
handled by the released quadratic rules where they apply. The statements
`monomial_dispatch` and `radical_dispatch` show strict decrease on the two
integer stages. Neither is a coverage certificate for the terminal solvers.

## Selectors and examples

- Each of the four Q2 patterns has a regular real and complex instance at
  `f=g=a=b=c=d=p=1`, `x=1`, `u=v=1`. Use `r=1/2` for either lowering rule
  and `r=-3/2` for either raising rule.
- The lower selector means `r-1/2` is a nonnegative integer. At `m=0,r=-1/2`
  dropping it would admit a vanishing divisor. At `m=-1,r=-1/2` the divisor
  is nonzero but the step moves away from the base. The upper selector means
  `r+1/2` is a negative integer. Dropping it admits `r=-1` (zero divisor)
  and at `r=-1/2` would move away from the base. A non-half-integral source
  order is not guaranteed to reach the half-integral base.
- For the raising rules `f=0` makes the divisor zero even at `x=1,g=1`.
  The reciprocal patterns have a pole at `x=0` with the other parameters
  as above. Free parameters, coefficient alignment, and regular source
  domains are necessary for the same reasons as in the first rules.

## Closed forms in the source variable

For the even base with `f,g>0`, put `S=Sqrt[f+g x²]`,
`A=ArcSinh[Sqrt[g] x/Sqrt[f]]`, `z=-Exp[-2 A]`, and `β=b p`. The primitive is

```
(A (L - 2 β Log[1-z]) - β A² + β PolyLog[2,z])/Sqrt[g]
```

The real theorem differentiates this result without using complex values.
The complex theorem also allows the Euler form with `r²=f`, `v²=g`,
`A=Log[(S+v x)/r]`, `z=-((S-v x)/r)²`, and denominator `v`.
The sign of `v` can be chosen so that the dilogarithm is off its slit, and
then the sign of `r` can be chosen to put the angle's logarithm off its slit.
`euler_chart_signs` proves this when `S,r` are nonzero. On the normalized
square-root branch the angle is `ArcSinh[v x/r]`; for positive real `f`
there is no additional exclusion from the written angle or dilogarithm.

For the reciprocal base with `f>0`, put `r=Sqrt[f]`, `y=S/r`, and use
`A=ArcTanh[y]` for `g<0` or `A=ArcTanh[1/y]` for `g>0`. The primitive is

```
(-(L-2 β Log[y]) A - β (PolyLog[2,1-y] + Log[y] Log[1+y] + PolyLog[2,-y]))/r
```

The complex result uses a sign of `r` with `y` off the log cut, and chooses
one of the two `ArcTanh` charts at the reference point. The choice remains
constant when differentiating. `arctanh_chart_exists` proves that one of
those charts is available away from `y=0,±1`; `g x²≠0` and `S≠0` exclude
those three values. Examples for the real closed forms are `f=4`, `g=3`,
`x=1/2`, `a=b=c=d=p=1`; `g=-3` also exercises the direct `ArcTanh` branch.

The coefficient sign is not sufficient to choose the complex chart.
With `L=1+Log[Q]`, `f=1`, `g=1`, `x=3 I/5`, the source is regular and
`y=4/5`, so the written outward argument `1/y=5/4` is on its cut. With
`g=-1`, `x=3 I/4`, the source is again regular and the written inward
argument is `y=5/4`. In both examples the coefficient `L−2 Log[y]` is
`1` on the local source domain, so the angle jump does not cancel.
`check_formulas.py` checks the jump across each cut and the derivative
in both complex directions with the alternative chart. The Lean
coverage proof chooses this alternative; the written sign selector
alone does not.

The integer-order terminals are proved in
[`RationalIntegerBases.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/RationalIntegerBases.lean)
and independently over ℝ in
[`RealRationalIntegerBases.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/RealRationalIntegerBases.lean).
The four base weights are `L`, `L/Q`, `L/x`, and `L/(x Q)`. The proof
constructs the first by parts, the second by two simple poles, and the
fourth by a split into `L/x` and `x L/Q`. The real `L/x` terminal needs
no real-root test: `t=x²` turns the log slope into one real letter at
`−f/g`. The `x L/Q` child uses the log-square primitive for varying `L`,
or a bare logarithm for zero slope.
The proofs require no sign of the complex root letters and introduce no
pole at `x=0` for the first two weights. These are coverage theorems,
not additional Rubi rules or a real interpretation of conjugate letters.
[`IntegerOrderCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/IntegerOrderCoverage.lean)
lifts these terminals to arbitrary integer quadratic and monomial orders,
including the separate bare chains. The terminal radical indices are `0`
and `−1`, and the first monomial order uses Q3 except at `r=−1`.
`integer_order_resonance_example_complex` checks `m=3`, `r=−2` at `x=0`
with `Q=x²−1` and `L=Log[Q²]`. The integer power has no radicand slit,
and the log argument is positive at the reference point. This is a
closure proof, not a change to the bundle's integer-order dispatch.
For a varying log the ℝ proof needs real quadratic roots only when `m`
is even and `r<0`: that chain uses `L/Q` as its terminal. With zero
log slope the bare integral times the stationary log suffices. All bare reciprocals are real,
using the released `ArcTan` formula for conjugate roots. An odd chain
uses the real origin-pole and first-order terminals instead. In Rubi,
the origin-pole shape stays with §3.4 rule 6 (the substitution `t=x²`);
the Lean theorem verifies the local square-coordinate primitive without
introducing a competing top-level rule.

In K's reciprocal complex chart the extra logarithm is `Log[z]`. Taking
`Log[-z]` would put that logarithm **on** its principal cut when the direct
`PolyLog[2,z]` fails at `z>1`. The two logarithms of the reciprocal chart
have the required logarithmic derivative without that exclusion. The
real-letter version has a separate real proof. The complex formulas do
not certify results as real expressions when the letters are conjugate
nonreal pairs.

### Exterior and circular charts

For `f<0` the even base uses `A=ArcSinh[S/Sqrt[-f]]` and `z=Exp[-2 A]`.
Replace the denominator `Sqrt[g]` of the positive-constant formula by the
prefactor `x/Sqrt[g x²]`. On the real exterior intervals, this prefactor
is `1/Sqrt[g]` on the right and `−1/Sqrt[g]` on the left. The complex proof
uses the same written expression: `g x²=Q−f` is off its slit whenever `Q`
is, so the prefactor is locally constant without requiring a sign test on
`x`. Try `f=−4`, `g=9`, `x=±1`, or `x=1+i/8` on the complex domain, and
`a=b=c=d=p=1`.

The four sign inputs (52465, 52466, 52471, 52472) use respectively
`(Q,W)=(Q₊,Q₊),(Q₊,Q₋),(Q₋,Q₊),(Q₋,Q₋)`, where
`Q₊=1+x²` and `Q₋=−1−x²`; take `L=Log[W]` and `β=1`. The first two
match the positive-constant even base, and the last two match the
exterior even base with `f=g=−1`. Each returns its displayed
`ArcSinh`–`PolyLog[2,...]` result directly, with no residual. At the
common witness `x=1+i` the two radicands are `1+2i` and `−1−2i`, so
both the original square-root and logarithm cuts are avoided.
`even_log_signs_regular_example` verifies all four differentiated
primitives at that point. It does not assert a holomorphic derivative
on the real-axis boundary of the negative argument or radicand.

For `f<0` the complex reciprocal base uses `r=i Sqrt[-f]` and the direct
argument `Y=S/r`; its imaginary part is strictly negative, so neither
that `ArcTanh` nor the two dilogarithms gains a cut. The complex even base
also allows `f>0>g` with the principal `Sqrt[g]`. These two complex facts
are distinct from a real rule for the exterior reciprocal or the circular
even base. A real projection of the corresponding complex expression is
not part of these rules.

For the terminal even rules the sign of `f` is essential to the formula:
using the positive-constant formula with `f=−4`, `g=9`, `x=1` can pick the
opposite normalized square root. Using the exterior formula at `f=4`,
`g=9`, `x=0` instead makes its prefactor singular in a regular source. In
the real positive-constant rule, changing `g=3` to `−3` gives a regular
source at `f=4,x=1/2` but no real `Sqrt[g]`. At `g=0` either even formula's
prefactor is undefined though a stationary source can be regular. In the
exterior rule `g≠0` also records what follows on its regular source domain.
For the reciprocal rules, using the direct angle at `f=4,g=3,x=1/2` or the
inverse angle at `f=4,g=−3,x=1/2` encounters the respective `ArcTanh` slit;
`g=0` gives the endpoint. The unweighted reduction at `g=0` is separate.
For complex `x`, both reciprocal angle charts may be needed at the same
coefficient signs; the Lean statements record their pointwise domains.

### Resonance and the homogeneous quadratic

- For `m=2,r=−3/2,f=g=a=b=c=d=p=x=1`, the Q1 lowering divisor vanishes.
  The resonance rule raises `r` by one. Its only logarithmic child is
  then eligible for Q1 lowering. Dropping resonance from this rule
  would replace a coefficient unequal to 2 by 2 (try `r=−1/2`).
  Dropping `f≠0` makes its divisor vanish, and dropping the positive-order
  selector admits `m=1,r=−1`, also a zero divisor.
- In the homogeneous rules with `g=v=a=b=c=p=x=1`, use `m=2,r=−1/2`
  for the nonresonant result and `m=0,r=−1/2` for the square. The discarded
  alignment constant must vanish: replacing `v x²` by `1+v x²` changes
  the log slope from `2 b p/x` to `2 b p x/(1+x²)` at `v=1`. A noninteger
  `m` can introduce a second power cut not covered by the integer-power
  statements. At resonance the nonresonant divisor would be zero; away
  from resonance the shifted weight is no longer constant, so the square
  gives an extra derivative term. At `b p=0` the square divisor vanishes
  even where the source is regular; that stationary case is not a square
  rule. At `g=0` no local power with a nonzero base justifies the formula.
- For the first-order pole take `f=g=u=v=a=b=c=p=x=1`. The exponent is
  exactly `−1`; the derivative of the logarithm provides the quadratic
  denominator and the monomial `x`. Dropping the divisor test permits
  `b=0`, whose source is regular but whose written quotient is undefined.
  The alignment test is necessary: at `u=2,v=1` the denominator supplied
  by differentiation is `2+x²`, not `1+x²`.

## Higher poles in K

After rational expansion, a pole `(e+h x)^m` with integer `m≤−2` has a
rational primitive. Parts leaves the bare rational kernel
`x (e+h x)^(m+1)/(f+g x²)`. No logarithm appears in this residual and the
integration variable stays `x`. For example, set `e=h=f=g=a=b=c=p=1`,
`m=−2`, `x=1`. At `m=−1` the divisor vanishes: the factor requires the
simple-pole kernel, not this rule. A nonintegral negative `m` need not
leave a rational residual. At `h=0,e=1` the source can remain regular but
the rule's divisor is zero. At `e=h=1,x=−1` the written source has a pole.
The inner power and outer logarithm still require their written domains.

[`AffineRationalChildren.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/AffineRationalChildren.lean)
proves closure of this bare child for all regular integer affine orders in
both fields. Write `y=x−q`, `q=−e/h`, and `J_j=y^j/Q`. Polynomial division
uses `Q=g y²+2gq y+Q(q)`. Starting from `J_0` and `J_1`, lower `j≥2` by
one or two. For `j<0` raise by one or two if `Q(q)≠0`. At a coincident
simple root (`Q(q)=0`, `q≠0`), first remove one factor of `y`; the remaining
child raises `j` by one. At the double root (`Q(q)=0`, `q=0`), only a bare
monomial remains. In each case the other terms are released monomial
integrals. The real bare inverse quadratic uses the released `ArcTan`
form when the roots are nonreal. These computations verify the bare
continuation after parts; they add no new Rubi selector.

For distinct real letters the direct and reciprocal dilogarithms can be
combined without a projection. With `z=(T-a)/(b-a)` define
`M=(1+z+Abs[1-z])/2`; the written dilogarithm argument `z/M²` is `z` left
of 1 and `1/z` right of 1. The log correction keeps `Log[1-z/M²]+Log[M]`.
The simple-pole proof adds the letter corrections, preserving the original
logarithm instead of splitting its phase. The complex square-root version
has a chart boundary at `Re[z]=1`; it is not by itself a coverage result.

### Written K simple poles

Write `q=-e/h` and `ell=Log[Sqrt[(x-q)^2]]`. A distinct root `r`
contributes `B` and `G` from the fold above with `T=x`, `a=q`, `b=r`.
Subtract `b p B` from the original `L` before multiplying by `ell`, and
add `b p G`. A coincident root instead contributes `-b p ell²/2`, and a
double root away from the pole counts twice. Divide the final result by
`h`. Differentiation cancels the `B` terms without splitting the branch of
`L`; none of these rules leaves a residual integral.

Here are regular samples (`a=b=c=p=1`, `h=2`):

| Rule | `e,f,g` | Points |
|---|---|---|
| `SimplePoleRealRoots` | `4,-1,1` | `3/2`, `-3/2`, `3/2+i/8` |
| `SimplePoleAtRoot` | `-2,-1,1` | `3/2`, `-3/2`, `3/2+i/8` |
| `SimplePoleDoubleLogRoot` | `4,0,1` | `3/2`, `-3/2`, `3/2+i/8` |

- In the distinct-real-roots rule, `g=0` makes `-f/g` undefined and
  `f=g=1` would require a nonreal root. Removing separation admits
  `e=-2,f=-1,g=1`, making the `r=1` fold divide by zero.
- In the coincident rule, changing `f=-1` to `-2` leaves the source regular
  at `3/2`, but the pole at `q=1` is no longer a letter of the log slope.
  With `e=f=0,g=1`, the two letters coincide and the remaining fold's
  divisor is zero. The double-root rule has the same obstruction at
  `e=0,g=1`. All three rules need `h≠0`: at `h=0,e=4` an otherwise
  regular source would be sent to a result that divides by zero.
- The real pole restriction is essential at `x=q` when that point is not
  a log root. The coincident rule gets exclusion of `x=q` from the source
  power domain. For the distinct and coincident rules a log root such
  as `x=1` is excluded by the same domain; for the double-root rule use
  `x=0`. At the regular real sample `x=3/2`, changing `c=1` to `-1`
  instead puts the written log out of its real domain and on the complex
  cut.
- For the distinct-root sample, `x=-2+i` puts the square of `x-q` on its
  principal-root cut without making the source singular. At `x=r+i`
  with either real root `r`, the corresponding `1-z` is nonzero purely
  imaginary and its square is on that cut. The same result-only
  obstruction occurs for the coincident rule with `x=-1+i` and the
  double-root rule with `x=i`; taking `c=i` avoids a source log cut at
  the latter point. These are exclusions of this written complex fold,
  not exclusions of the integrals themselves.

The parts rule above also handles polynomial orders `m≥0` and then admits
`e+h x=0`. For example `m=2,e=h=f=g=a=b=c=p=1,x=-1` is regular.

### Conditional result charts

The direct `ArcTanh[y]` and reciprocal `ArcTanh[1/y]` rules give two
`ConditionalExpression` results for the same source pattern. The condition
is part of the result, not an `Int` selector. The principal `Sqrt[Q]/Sqrt[f]`
is off the log cut for regular `Q`, so no second root sign is required there.
`arctanh_conditional_chart_cover` shows that the direct or reciprocal
inverse angle is regular. Try `f=1,g=-1,x=3/5` for the direct result and
`f=g=1,x=3/4` for the reciprocal one, with `L=1+Log[Q]`.

For two distinct quadratic letters away from the pole, each of the signed
bare logs is paired with the four direct/reciprocal letter combinations in
`3.4.m`. `distinct_pole_conditional_chart_cover` proves their joint domain
coverage, and `distinct_pole_conditional_chart_holds` proves their derivatives.
The `D` and `R` in a result name denote the direct and reciprocal letter
choices. The alternatives are local and are not pasted into one function.

The even base has four source-variable Euler formulas, using the signs
of the two constant square roots. They preserve the actual source
square root. `even_conditional_chart_cover` proves joint coverage of the
written angle and dilogarithm cuts. On the normalized `ArcSinh` chart the
logarithmic angle agrees with the usual inverse hyperbolic sine; the
Euler logarithm is retained for the other fixed signs.

For a pole at one of the nonzero roots, only the other letter needs a
dilogarithm. `coincident_pole_conditional_chart_cover` checks the two bare
logarithms and the two choices for that letter. When the quadratic has a
double root away from the pole, the distinct-pole formula uses the same
letter twice. At a double root coinciding with the pole the homogeneous
log-square or constant route applies.

### Proven local coverage versus written dispatch

`ComplexBaseCoverage.lean` proves that the two Q4 bases have local complex
charts wherever the written nondegenerate sources are regular. The root
sign and the reciprocal choice stay fixed on the neighborhood. For K,
`ComplexPoleCoverage.lean` proves coverage of distinct and coincident
complex pole letters with a frozen direct or reciprocal choice and either
`Log[x-q]` or `Log[q-x]` for the bare pole in the source variable. The
proof selects the sign locally; no reference point appears in the formula.
For each distinct letter, `complex_distinct_letter_chart` certifies both
the derivative and an open neighborhood on which the same guard holds.
This removes the fold's result-only
exclusions at theorem level, not from the written single-form rules.
`ComplexPoleObstruction.lean` shows that this is necessarily a local
coverage result. For `Log[1+x^2]/(x-1)` the source logarithm is analytic
throughout the disc `|x-1| ≤ 1/4` and the full boundary circle is regular
for the integrand. The circle integral is `2 Pi I Log[2]`, which is
nonzero, so no single-valued result can have the required derivative at
every point of that circle. Removing a written fold's result-only cut
therefore requires overlapping local alternatives, not gluing those
alternatives into an everywhere differentiable piecewise result.
`RealPoleCoverage.lean` covers finite sums of real letters independently;
it does not cover a conjugate pair of nonreal roots in a real integrand.

`WorkExamples.lean` also proves the complex circular even primitive
(52467 and 52481) and the real reciprocal primitive (52504 and 52517
with the indicated change of coefficient sign). These are source-variable
specializations and do not assert that a released Rubi run selects a rule.

### Reciprocal integer order and conjugate pairs

`SplitReciprocalPole` separates the poles of `L/(x Q)` into the affine
simple pole `L/x` and the first-order pole `x L/Q`. The two residuals are
strictly simpler: neither has both weight factors. Try `f=g=a=b=c=d=p=x=1`.
Dropping `f≠0` makes the result divide by zero even at `g=x=1`; use the
homogeneous dispatch there. Dropping alignment lets the second child
miss the first-order pole closure (try `u=2,v=1,f=g=1`). Taking `x=0` or
`Q=0` makes one of the original denominators vanish.

The circular and exterior reciprocal rules use the half-sum of the two
closed forms with opposite imaginary scale. Each summand is proved as a
complex primitive on the regular source domain. K with conjugate log
roots instead adds both letter corrections, with the original `L` and
one bare pole logarithm. All three written formulas use `I` (the
registered `ImaginaryI`) and `PolyLog[2, …]`, without a projection.

| Complex rule | Regular examples (`a=b=c=d=p=1`) | Scope of the sign selector |
|---|---|---|
| `CircularArcsinhPair` | `f=4,g=-3,x=1/2` or `1/2+i/8` | At `f=0` or `g=0` a displayed divisor vanishes despite possible regular source values. At `g>0` the terminal real-scale `ArcSinh` rule already applies; the pair is for the imaginary-scale case. |
| `ExteriorArctanhPair` | `f=-4,g=9,x=±3/2` or `3/2+i/8` | At `f=0` the root scale vanishes. At `f=4,g=9,x=1` the paired direct `ArcTanh` crosses its cut; the outward reciprocal-argument rule applies instead. |
| `SimplePoleConjugateRoots` | `f=2,g=1,e=4,h=2,x=3/2` or `3/2+i/8` | With `f=-1,g=1,e=4,h=2,x=3/2`, a direct real-root dilogarithm argument exceeds one; the separate folded real-root rule handles it. At `g=0` or `h=0` the displayed root ratio or pole scale is undefined. |

The source and result guards still matter. For the angle pairs, changing
`c=1` to `-1` at the real sample puts the varying log on its slit, and
replacing `u=d f` by `d f+1` destroys the required proportional log
slope. With `f=4,g=-3,x=2` the circular source radical is on its slit; for
nonintegral `p=1/2`, choosing `d=-1` at the original circular point puts
the inner power on its cut independently of the radical. The same inner
power test applies at the exterior sample. For the K pair, `e=-2i√2`,
`h=2` causes coincidence, and `x=-2+i` puts the square in the bare
pole logarithm on its cut. At `x=2+2i√2` one normalized letter is `z=2`,
so the direct dilogarithm is on its cut even though the source can be
regular. The frozen direct/reciprocal coverage theorem supplies a local
complex primitive there; the written direct pair is not that selector.

The three pair rows in the ledger are **complex only**. The real variant
of the nested quartic rule replaces its imaginary terms by a real
hyperbolic phase. The real variants of the inverse-angle `PolyLog` rules
use real logarithmic residuals or `PolyLog` with real arguments. Neither
interprets `ImaginaryI` or dilogarithms at complex arguments as real
heads. Thus the symmetric expressions are tested for real values on the
real source intervals but are not typed real rules in this bundle.

### The origin pole of the rational weight

For `Int[L/x,x]`, release §3.4 rule 9 (converted row 6) already
substitutes `y=x²` and multiplies by `1/2`. Its affine child has the
same shape as C’s final pole. Write `z=−g x²/f` for the pulled-back
letter, with `f g≠0` and `x≠0`. On the released chart use
`(L Log[z]+b p PolyLog[2,1−z])/2`. If its log fails on a regular real
source, use C’s direct result in `x`:
`((L−b p Log[1−z]) Log[x²]−b p PolyLog[2,z])/2`.
For `f=g=c=p=1` and `x=±1`, the released letter is `−1`, so the direct
chart is used. For `f=c=p=1,g=−1,x=±1/2`, the released letter is `1/4`,
and the released chart stays in place. Both examples have regular
source logs and also give regular complex charts.

`QuadraticLogAtZero.lean` proves the two formulas independently over
both fields. The real K coverage uses this result for its zero-intercept
simple pole. The direct complex proof also guards the slit of `x²`;
for instance `x=i,f=2,g=1,c=p=1` makes that square negative despite a
regular source. Complex source coverage outside these displayed charts
still uses the normalized pole-letter proof. The literal handoff to the
affine child is checked in `check_mobius_cube_work.py`; no new quadratic
origin rule preempts the released substitution.

### Released bare-weight children at the work order

For `r=−1/2`, write `B_j=Int[x^j/Sqrt[f+g*x²],x]`. The Q1 work
orders use the following continuations. Numbers give the 4.17.3.0
release table first and the converted table in parentheses where they
differ. These are checks of the bare children, not new integration rules.

| Bare order | Released continuation |
|---|---|
| `1` | §1.1.2.2 rule 2, with `p=−1/2`. |
| `3,5,7` | §1.1.2.2 rule 4 (5) substitutes `t=x²`; §1.1.1.2 rule 21 (12) expands `t^((j−1)/2)*(f+g*t)^(-1/2)` into affine powers, integrated by §1.1.1.1 rule 23 (4). |
| `2` | §1.1.2.2 rule 23 (24) decreases to `B_0` (`c=1`). Here the binomial is elementary because `p+(m+1)/2` is integral. |
| `0` | §1.1.2.1 rules 16 (17) and 17 (18) give the two real interior base formulas for `f>0`; rule 18 (19) for `Not[GtQ[f,0]]` substitutes `x/Sqrt[f+g*x²]` and leaves a bare quadratic reciprocal. |
| `−2` | §1.1.2.2 rule 3 has the exact resonance `m+2*p+3=0`. |
| `−4,−6` | §1.1.2.2 rule 6 (7) raises the monomial order by two until `B_−2`. |
| `−3` | §1.1.2.2 rule 4 (5) leaves `t^(-2)*(f+g*t)^(-1/2)`; §1.1.1.2 rule 20 (11) raises `−2` to `−1` with the same second factor. |
| `−1` | §1.1.2.2 rule 4 (5), then §1.1.1.2 rule 43 (40) with the square-root factor first, leaves an unweighted quadratic reciprocal in `Sqrt[f+g*t]`. For example, the inward real chart and the exact multipliers are shown for 52478 in [the Q1 trace](first-rules.md#worked-reciprocal-reductions-52478-and-52482). |

[`WorkPrimitiveCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/WorkPrimitiveCoverage.lean)
checks that the Q1 steps lift the half-power bases to every admissible
integer monomial order, with no exclusions beyond the source pole when
`m < 0`. Over ℂ, `work_half_power_covers_complex` discharges the base
and bare-child obligations on the regular source domain. This is a local
existence theorem with fixed analytic chart choices, not a claim that the
written Rubi selectors make those choices.
[`RealWorkPrimitiveCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/RealWorkPrimitiveCoverage.lean)
closes all real bare children, including the circular `ArcSin` and the
exterior `ArcTan` reciprocal. It closes the log-weighted chain wherever
its terminal real log rule is available: positive odd orders for all
nondegenerate signs, even orders with `g>0`, and negative odd orders
with `f>0`. At the work half-power, `negative_even_half_log_covers_real`
also closes every negative even order, for all nondegenerate signs: at
`m=−2` the raised logarithmic child has zero coefficient. Circular
nonnegative even orders and exterior negative odd orders still lack a
typed real terminal rule; the bare children are not the obstruction.

[`OddOrderCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/OddOrderCoverage.lean)
extends the closure from `r=-1/2` to `r=k-1/2` for every integer `k`,
with `m` still symbolic. It verifies that the Q1 denominator only
vanishes at `m+2 k=0`, that one Q2 raise at that resonance decreases
the monomial score and unblocks Q1, and that the terminal Q2 steps move
toward `k=0`. Both the log-weighted and bare closures are proved. The
end-to-end theorems cover complex source charts and the same real
terminal cases as for `r=-1/2`, with both real bare bases available for
all nondegenerate coefficient signs. These existence proofs do not replace the
selectors or assert executable Rubi coverage for complex chart choice.

These paths assume nonzero `f,g`. The degenerate constant and homogeneous
weights go to their separate rules. The table identifies a released
continuation on its chart; it does not enlarge the mathematical domain of
a particular released inverse-angle formula across a cut.

### Degenerate and stationary weights

[`StationaryQuadraticCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/StationaryQuadraticCoverage.lean)
collects the Q0 dispatch theorems. When `g=0`, the source is a constant
multiple of a monomial: use the released monomial rule or its order `−1`
logarithm. When `f=0` and the source base is nonzero, the nonresonant
formula, varying-log square, and stationary resonance cover the three
cases. On the complex charts a pole logarithm is normalized at the
nonzero reference point; the reference is fixed during differentiation.

After removing a stationary log, a nonnegative integral quadratic power
can be expanded into individual bare monomials. For example,
`q=1−x²`, `r=2`, `m=0` gives `1−2x²+x⁴`, which integrates through
`q=0` at `x=1`. At `x=0` the guard on `m` matters: `m=−1` and `q=1−x²`
leave a pole. For a real homogeneous root the bare weight is
`Sqrt[g]^k x^m Abs[x]^k` with `m≥0`, `g≥0`, `k>0`; the primitive is
`Sqrt[g]^k x^(m+1) Abs[x]^k/(m+k+1)`, including at `x=0` (try
`g=4,m=0,k=1`). This last identity concerns the continuous value of the
written weight, not an enlargement of the nonzero-base domain used for
fractional powers in the varying-log reductions. These are coverage
proofs for released bare continuations, not additional `.m` rules.

For `b p=0` on a regular nondegenerate radical chart, the same file
proves stationary odd-half-power coverage at every admissible monomial
order, over each field independently. No sign restrictions from the
varying-log terminals are needed. For instance, with `b=0`, the circular
case `f=4,g=−3,m=0,r=−1/2,x=1/2` reduces to the released bare `ArcSin`
formula. Removing stationarity is not valid: with `a=b=c=d=p=1`
at the same point the derivative of the original log is nonzero.

### Aligned coverage in the written shape

[`AlignedCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/AlignedCoverage.lean)
combines Q0–Q4 over the complex regular source charts at all integer
monomial orders and all half-integer quadratic orders. It splits by the
parity of twice the quadratic order *before* testing the radical cut.
Thus an even order is allowed at a negative quadratic value, provided
the inner power and varying outer log themselves are admissible.
`aligned_pattern_covers_complex` starts with the two written quadratics
and derives a single proportionality scale from `u g = v f`; it does not
split the log or distribute a principal power over a product.

The parallel real theorem records three outstanding varying-log
terminals: the circular even radical, the exterior reciprocal radical,
and the rational even negative quadratic order with nonreal letters.
The circular even restriction does not apply to the negative even
monomial chain at the work half-power: its Q1 resonance uses a bare
circular primitive instead.
The stationary theorem needs none of these terminal selectors. For a
closed nonnegative integer power the stationary polynomial theorem
also covers `Q=0` in both fields. The coverage proofs assert local
primitives, not dynamically selected auxiliary charts in the `.m`
bundle. K with a general affine pole is covered by its separate
pole-letter theorems on the domains described above.

[`AlignedWorkDomain.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/AlignedWorkDomain.lean)
instantiates the assembly at the work order and states the derivative with the
written `Sqrt[Q]` denominator and the original two quadratics. All 55 orders
are included on the regular complex source domain, without an auxiliary chart
hypothesis. On the regular real source, the two remaining nonstationary
selectors are `g_eff>0` for nonnegative even monomial orders and `f>0` for
negative odd orders (`g_eff` is the coefficient of `x²` in the radical):

| Work group | Real coverage at nonzero coefficients and varying log |
|---|---|
| 52465 | Real even base. |
| 52466, 52471, 52472 | No regular real source; the proved complex formulas are off the written cuts. |
| 52467, 52480, 52481 | Circular even terminal, recorded as complex only. |
| 52508, 52520, 52521, 52533, 52534, 52546 | Real on the positive `g_eff` branch; the regular circular branch is complex only. |
| 52478, 52479, 52504–52506, 52517 | `f>0` as written; real reciprocal terminal. |
| 52530–52532, 52544, 52545 | Real on the positive `f` branch; the regular exterior reciprocal branch is complex only. |
| Other 31 work inputs | Q3 or the bare Q1 resonance; no weighted Q4 selector. |

The selectors in this table are for the existing typed real terminals, not
conditions for the existence of a local real antiderivative. The cases with
vanishing coefficients or stationary logarithm use the separate arguments
in the coverage assembly.

[`AffinePoleCoverage.lean`](../../OSR/RubiExtension/Chapter03/Section03_04/AffinePoleCoverage.lean)
combines the K parts and simple-pole continuations. The complex result
covers every integer affine order on the regular nonzero-quadratic source
domain. It includes coincident letters, the double root, and constant
affine or quadratic coefficients. The real result covers the same
branches except a nonzero simple pole against a varying logarithm with
nonreal roots. The real origin pole is different: in the square coordinate
both root terms become one real letter, irrespective of the sign of
`−f/g`. The proofs use the resulting expressions in `x`; the square
coordinate is used only to justify the origin-pole primitive.
