# Different slopes: finite harmonic expansion over ℂ

For two nonstationary circular angles with `d ≠ ±b`, the new downvalue in
[`4.7.m`](../4.7.m) expands an integer power of sine or cosine while leaving
the other angle's positive integer power of secant, cosecant or tangent
unchanged in the frozen run. The post-holdout rule also accepts positive
integer powers of cotangent, with the same proof and the sine-nonzero source
domain. A bare head binds its optional exponent to 1. There are `m+1`
harmonics before collecting; each residual has one angular factor, so it
cannot call the new rule again. The zero harmonic has no exponential.
Try released constructive routes first, including §4.7.9 #43 and #46 for
first-power sine or cosine times tangent. Neither the expansion nor its
Lean proof assumes irrational slopes. The elementary shortcut for a known
rational slope ratio is still open, and there is no real-head export.

## First replay: 74589

For `Csc[c+d*x]*Sin[a+b*x]`, B0 uses `m=n=1`. It leaves
`Int[E^(I*b*x)*Csc[c+d*x],x]` and
`Int[E^(-I*b*x)*Csc[c+d*x],x]`, with respective coefficients
`E^(I*a)/(2*I)` and `-E^(-I*a)/(2*I)`. The exponent constants sit outside
`Int`; both residuals literally match released §4.7.7 #24 with base `E`.
There is no phase shift of the angle in either residual.

Let `V=c+d*x`. With sign `s=±1`, the written #24 result is

```text
-2*I*E^(I*V)*E^(s*I*b*x)/(I*(d+s*b)) *
  Hypergeometric2F1[1, (1+s*b/d)/2, (3+s*b/d)/2, E^(2*I*V)]
```

This closes both residuals on the common chart: `d` and `d±b` are nonzero,
`(1±b/d)/2` are not nonpositive integers, and `E^(2*I*V)` is off `[1,+∞)`.
The last condition in particular excludes the source pole. For example, at
`b=13/10`, `d=69/100`, the parameters are `199/138` and `-61/138`; both are
admissible. At `b=3*d` the negative mode instead has second parameter `-1`,
so the original #24 result does **not** justify a solve for that mode. At
`V=-I` the argument is `E^2` on the cut, even though the source is regular.
The complementary chart below covers `V=-I` at nonresonant slopes.
The complex slit theorem for the written #24 is in
`OSR/Rubi/Chapter04/Section04_07_07/ProofsCosecantOnHypergeometricSlit.lean`.

With `mpmath`, run:

```sh
python3 scripts/check_two_angle_harmonics.py /path/to/two-angles/work.json --id 74589
```

One B0 match and two literal release matches; no unevaluated residuals. The
replay differentiates the parsed result numerically at six regular points
(85 digits; two real and one complex point for each parameter assignment).
It does not run Wolfram or claim that the released selectors themselves
check all the formula's domain conditions. Examples are from Nasser M.
Abbasi's [12000.org collection](https://12000.org/).

## Release audit for the 29 work cases

The literal replay runs the listed release patterns and B0, not a generic
symbolic or numerical integrator. Numeric evaluation of `Hypergeometric2F1`
is only for checking the derivative of an already written terminal.

| Released rules | Literal scope and conditions |
|---|---|
| §4.7.7 #11–12 | Integer tangent/cotangent powers. #11 matches both tangent work cases. Its `ExpandIntegrand` expands the two affine binomials in the common exponential. The resulting terms close by §2.3 #1 (nonzero exponential rate) and #58 (Gauss chart, not an unconditional terminal). #12 has the opposite pole sign and is not reached by these work inputs; it closes the nonzero cotangent modes in the post-freeze regression. |
| §4.7.7 #17–18 | Lower positive secant/cosecant order by two for `n>2` and `λ²+(n−2)²*d²≠0`, with exponential rate `λ`. Terminal #15–16 handles equality in that test for `n>2`. The literal paths on the symbolic work inputs take #17–18 where applicable. |
| §4.7.7 #21, #23 | Shifted forms with explicit quarter-period shifts. Not needed for the work rows; the phase factor and argument absorb the same `k*Pi`, so they do not furnish a reciprocal chart. |
| §4.7.7 #22, #24 | Secant and cosecant terminals at integer residual order `N`. Require `d≠0`, `α=N/2+λ/(2*I*d)` not a nonpositive integer, and respectively `-E^(2*I*V)` or `E^(2*I*V)` off `[1,+∞)`. In particular `2*I*d*α` cannot vanish. These are conditions of the **written result**, not all tested by the released Rubi selectors. |
| Zero harmonic | Deactivate by §4.1.0.1 #1. The released `UnifyInertTrigFunction` maps a lone secant power to cosecant at `V+Pi/2`. Use §4.5.1.1 #1/#2/#4 or §4.3.1.1 #1/#3, with released linear powers for the elementary residuals. The written `ArcTanh` and `Log` must stay off their cuts. |

For #58 in this replay, the binomial power is `p<0`, the affine exponential
rate `λ` is nonzero, and the Gauss second parameter `λ/(2*I*d)` must not be
a nonpositive integer. Its argument is the signed exponential for that
binomial (minus the exponential for tangent). These restrictions, those
in the table, and the original source domain are checked on the returned
expression, not by comparing it with a stored answer. An example on the
cut (`V=-I` for the order-one cosecant form) and an order-one resonance
(`λ=-3*I*d`) show why this is **conditional closure**, not full coverage of
all regular source points or all slope specializations. Lane H's written
same-angle product and linear-combination rules do not match a single
secant/cosecant power there; neither #17–18 nor their zero-test variants
apply at order one.

```sh
python3 scripts/check_two_angle_harmonics.py /path/to/two-angles/work.json --expect 29
```

All **29 of 29** work expressions closed on the stated charts: 17 cosecant,
10 secant, and 2 tangent cases, at **174** derivative checkpoints. No work
expression was counted merely for reaching a one-angle residual. This is
not an unconditional solve count on complex cuts or at resonant slopes.
See the [final report](report.md) for the one-time Part 2 holdout.

## B1: reciprocal chart shared with the exponentials family

For a lone `E^(r*x)*G[V]^n`, write `V=c+d*x`, with positive integer `n`
and `d≠0`. For `Sec`, take `(s,K)=(-1,2)`; for `Csc`, take `(s,K)=(1,2*I)`.
The released Gauss argument is `z=s*E^(2*I*V)` and its second parameter is
`α=n/2+r/(2*I*d)`. Use the reciprocal `w=s*E^(-2*I*V)=1/z`, with
`p=r-I*n*d` and `β=p/(-2*I*d)=n-α`. The new literal result is

```text
K^n*E^(-I*n*V)*E^(r*x)/p*Hypergeometric2F1[n,β,1+β,w]
```

Its domain is exactly the prescribed Gauss chart: `β` is not a nonpositive
integer and `w` is off `[1,+∞)`. The first restriction already implies
`p≠0`; the second excludes the source pole, without any restriction on
`r` or a separate source-domain premise. The `.m` rule puts these local
conditions in `ConditionalExpression`, not a symbolic `Int` selector
that would be asked to decide a cut in a free integration variable. It
uses `Arg` and `Abs` for the cut and introduces no special-function head.
The Lean theorem `reciprocal_gauss_chart_holds_complex` differentiates this
formula, with integer powers and no unwritten branch assumptions.

**Dispatch.** Keep all constructive release routes first. At written
§4.7.7 #22 or #24, retain the released formula on its valid chart. If its
argument is on the cut and `α` is admissible, try the new literal terminal
with its own chart guard. An unmodified release dispatcher does not check
that cut; simply appending this downvalue to it would not repair the result.
The Python replay makes this local choice at the centre of each derivative
check and differentiates that same formula nearby. It does not splice two
primitives into one or assert that their constants agree on overlap.

**Coverage.** `gauss_chart_coverage` and `gauss_direct_eq_one_iff_pole`
prove that the reciprocal argument is off-cut whenever the released
argument is on the cut and the input is not at an angular pole. In fact
`z>1` there, so `0<w<1`. With both parameters admissible, the charts cover
every regular point. If `β` is a nonpositive integer and `α` is admissible,
only the direct chart is used: the remaining regular points are exactly
`z>1`. If `α` is a nonpositive integer, the dispatcher leaves that
specialization open under B2 instead of trying to repair it with B1.
Poles at `z=1` are not regular points. This is a coverage result for the
lone `Sec`/`Csc` terminal, not for tangent or zero-frequency terminals.
The replay regression checks both heads at irrational `b/d=Sqrt[2]`,
including both harmonics of 74589 on the direct cut.

### Resonance belongs to B2

For a nonzero harmonic `k=m-2*j`, `r=I*k*b`. If `α=-l` or `β=-l` for a
nonnegative integer `l`, then `b/d=-(2*l+n)/k` or `(2*l+n)/k`, respectively
(`gauss_harmonic_resonance_ratio` in Lean). The tangent-binomial parameter
`r/(2*I*d)` gives `b/d=-2*l/k` when it resonates. These ratios are rational;
the elementary rational-slope route is open, with no new rule. In 74589
at `b=3*d`, `n=1`, the negative harmonic has `α=-1` even at regular points
such as `V=1/2`. The positive harmonic has `β=-1`, so it cannot use the
reciprocal chart at `V=-I`. Lane H does not provide a lone secant/cosecant
terminal on that chart; this is the shared extension, not a second copy.

### Two failures in the written Rubi release (not posted)

Both examples are literal matches of the pinned Rubi 4.17.3.0 §4.7.7 #24;
its selector tests `FreeQ` and integer order but not either missing domain
condition. These are failures of the written result at regular source
points, independently of what a Wolfram kernel might return for boundary
values or whether a broader dispatcher selects a different rule first.

| Failure | Input and written result | Regular point where the derivative fails |
|---|---|---|
| Gauss argument on the cut | `E^(I*x)*Csc[x-I]` → `-E^(I*(x-I))*E^(I*x)*Hypergeometric2F1[1,1,2,E^(2*I*(x-I))]` | `x=0`, argument `E^2`. Off the cut the result is `E^(-1)*Log[1-E^(2+2*I*x)]`. The two real one-sided limits of this expression differ by `-2*Pi*I/E` (right minus left), so no assigned principal boundary value makes it differentiable at zero. |
| Nonpositive Gauss parameter | `E^(-3*I*x)*Csc[x+I]` → `E^(I*(x+I))*E^(-3*I*x)*Hypergeometric2F1[1,-1,0,E^(2*I*(x+I))]` | `x=0`, argument `E^(-2)` inside the disk. The sum with parameters `(1,q;q+1)` has the series coefficients `q/(q+j)`. At `q=-1` the `j=1` term gives a nonzero residue `-E^(-2)` and no other term has that pole. The primitive is undefined, hence has no derivative there. |

No Wolfram Engine or Mathematica run was used for either reproduction.
