# Different slopes: finite harmonic expansion over ℂ

For two nonstationary circular angles with `d ≠ ±b`, the new downvalue in
[`4.7.m`](../4.7.m) expands an integer power of sine or cosine while leaving
the other angle's positive integer power of secant, cosecant or tangent
unchanged. A bare head binds its optional exponent to 1. There are `m+1`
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
| §4.7.7 #11–12 | Integer tangent/cotangent powers. #11 matches both tangent work cases. Its `ExpandIntegrand` expands the two affine binomials in the common exponential. The resulting terms close by §2.3 #1 (nonzero exponential rate) and #58 (Gauss chart, not an unconditional terminal). #12 has the opposite pole sign and is not reached by these work inputs. |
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
apply at order one. No duplicate B1 rule or rational-ratio shortcut is
introduced here.

```sh
python3 scripts/check_two_angle_harmonics.py /path/to/two-angles/work.json --expect 29
```

All **29 of 29** work expressions closed on the stated charts: 17 cosecant,
10 secant, and 2 tangent cases, at **174** derivative checkpoints. No work
expression was counted merely for reaching a one-angle residual. This is
not an unconditional solve count on complex cuts or at resonant slopes.
Part 2 held-aside work is reserved for the end, after terminal ownership and
coverage are settled.

### Boundary for the shared B1 follow-up

A nonzero harmonic of integer frequency `k=m-2*j` has rate `I*k*b`.
For a reciprocal angular power the direct Gauss parameter is
`N/2+k*b/(2*d)`. If it equals `-l` for an integer `l≥0`, then
`b/d=-(2*l+N)/k` is rational. For the tangent-binomial route, the same
argument gives `b/d=-2*l/k`. Thus nonzero-mode parameter resonance only
arises at rational-ratio specializations, although the branch-cut problem
also occurs at irrational ratios (for example `b/d=Sqrt[2]` with `V=-I`
for cosecant). A reciprocal chart would cover that particular nonresonant
point without a rational-ratio rule. This is not a claim that the
rational-ratio shortcut has been implemented or that it would solve every
branch automatically.

In lane H's current `04_07.m`, the rules using a written `Csc` or `Sec`
with the opposite basic head require that basic head to be present and its
order nonzero. They do not bind to a lone reciprocal power. Lane H's
integer-order tangent residuals already have the released path used above;
no new same-angle normalization is needed to replay the work cases.
