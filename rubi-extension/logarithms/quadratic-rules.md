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

### Proven local coverage versus written dispatch

`ComplexBaseCoverage.lean` proves that the two Q4 bases have local complex
charts wherever the written nondegenerate sources are regular. The root
sign and the reciprocal choice stay fixed on the neighborhood. For K,
`ComplexPoleCoverage.lean` proves coverage of distinct and coincident
complex pole letters with a frozen direct or reciprocal choice and a
normalized pole logarithm. This removes the fold's result-only
exclusions at theorem level, not from the written single-form rules.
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
