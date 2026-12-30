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
