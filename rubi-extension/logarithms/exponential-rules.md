# E: exponential charts for single logarithms

## 52578: the unweighted direct tanh chart

The work input `Log[a+b*Tanh[c+d*x]]` matches
`integration.rubiExtension03_05TanhLogExponentialBase` directly. No
substitution, power insertion, or log expansion is required. With `z=Exp[2*c+2*d*x]`,
`u=-(a+b)*z/(a-b)`, `v=-z`, and `L=Log[a+b*Tanh[c+d*x]]`, the one
rule returns

```
x*(L-Log[1-u]+Log[1-v])-(PolyLog[2,u]-PolyLog[2,v])/(2*d)
```

There is no residual. The real and complex proofs differentiate the
written logarithms; neither replaces a principal logarithm by the log
of its factors. The result is local on the indicated direct chart, not
on the cuts of the output functions.

- `a=2`, `b=d=1`, `c=x=0` satisfies both the real and complex guards.
- `d=0` with the other values unchanged makes the result divide by zero
  for a regular constant input. The release already integrates constants.
- `a=b=1`, `c=x=0`, `d=1` gives a regular input, but the normalization
  divides by `a-b=0`. A separate monomial numerator chart is needed there.
- If `a=x` were accepted as a coefficient, take `b=d=1`, `c=0`, `x=2`.
  The numerator coefficient in `u` would vary; differentiating the
  returned expression includes its derivative, not present in the rule.
- The cut for `u` is independent: at `a=1/2,b=d=1,c=x=0`, the
  source is regular and positive, but `u=3`; the direct real dilogarithm
  is not defined there. At `c=i*Pi/2,x=0` the denominator coordinate
  reaches `v=1` and the original hyperbolic tangent has a pole. With `a=-2`,
  `b=d=1` and `c=x=0`, the source is on the complex log cut even though
  both dilogarithm arguments are off their cuts.

## Direct-chart traces for the other inputs

The unweighted patterns require a written additive intercept in the log
argument. Thus the single-product controls 49539, 49542, 49579–49580 and
49583–49584 do not enter the new charts. Powers of the whole log and
negative affine weights also do not enter the block: it matches the log
itself and, for a weighted rule, requires positive integer order. Keep
existing released dispatch for these shapes.

The four heads have separate patterns, so no conversion from one
trigonometric or hyperbolic head to another is needed. In the positive
weight patterns, `m_.` matches a missing exponent with value `1`, not
`0`. The unweighted patterns match the missing weight itself.

For each row set `z=Exp[lambda*c+lambda*d*x]` and `k=lambda*d`.
The corresponding unweighted rule uses the same primitive as 52578,
with `2*d` replaced by `k` and the following literal letters:

| Head | `lambda` | `u` | `v` | Unweighted | Weighted `m` |
|---|---|---|---|---|---|
| Tan | `2*I` | `-(a-b*I)*z/(a+b*I)` | `-z` | 52568, 52589 | 52586: 3, 52587: 2, 52588: 1 |
| Cot | `2*I` | `(a+b*I)*z/(a-b*I)` | `z` | 52573, 52595 | 52592: 3, 52593: 2, 52594: 1 |
| Tanh | `2` | `-(a+b)*z/(a-b)` | `-z` | 52578, 52601 | 52598: 3, 52599: 2 |
| Coth | `2` | `(a+b)*z/(a-b)` | `z` | 52583, 52607 | — |

With `A=e+f*x`, `P=A^m` and `V=A^(m+1)/(f*(m+1))`, each
weighted rule returns `V*(L-Log[1-u]+Log[1-v])` plus the two
integrals `Int[P*Log[1-u],x]-Int[P*Log[1-v],x]`. Each residual
with nonzero letter coefficient
has the literal 4.17.3.0 table’s §3.5 rule 7 form, with outer log constant `1`,
`F=E`, inner multiplier and outer exponential order both `1`,
intercept `lambda*c`, slope `k`, and coefficient of the exponential
opposite to that of the letter. `Exp[t]` is Wolfram Language's `E^t`.
No replacement of a trigonometric log later in the trace is needed.

For either letter `w`, §3.5 rule 7 returns
`-P*PolyLog[2,w]/k+(f*m/k)*Int[A^(m-1)*PolyLog[2,w],x]`.
Then the released §8.8 rule 22 matches each positive residual exponent,
using the same exponential intercept and slope and increasing the
polylogarithm order by one. At exponent zero the power evaluates to
`1` and §8.8 rule 21 matches without a weight. Thus the final result is
`V*(L-Log[1-u]+Log[1-v])+D_m[u]-D_m[v]`, where the expansion below
has no residuals:

```
D_1[w] = -A*PolyLog[2,w]/k + f*PolyLog[3,w]/k^2
D_2[w] = -A^2*PolyLog[2,w]/k + 2*f*A*PolyLog[3,w]/k^2 - 2*f^2*PolyLog[4,w]/k^3
D_3[w] = -A^3*PolyLog[2,w]/k + 3*f*A^2*PolyLog[3,w]/k^2
         - 6*f^2*A*PolyLog[4,w]/k^3 + 6*f^3*PolyLog[5,w]/k^4
```

For Tan use `a=2,b=d=1,c=x=0`; for Cot use the same parameters
with `c=Pi/4`; for Tanh use the 52578 witness. For Coth use
`a=3,b=d=1,c=-1,x=0`, where both real letters are less than `1`.
All also work with `e=f=1,m=1` in their weighted patterns. A zero
`f` gives a zero divisor at a regular constant weight. A nonintegral
positive `m`, e.g. `1/2`, runs to exponent `-1/2` instead of the
unweighted released base. The zero-order shape is assigned to the
unweighted rule. These are termination selectors, not necessary conditions
for the parts identity by itself. The weighted rules do not divide by the
exponential slope; at `d=0`, use the released constant-factor rules rather
than applying the displayed formulas for `D_m`, which divide by `k`.

For example, in the weighted Tan witness the denominators of the written
letters fail at `a=-I,b=1`; for Cot use `a=I,b=1,c=Pi/4`. The original
logs in those two examples are regular. At either of these intercepts
the failing numerator uses a single exponential monomial instead of an
affine exponential. For the complex Tan and Cot formulas take `c` so that
`z=-1` or `z=1`, respectively, to see the original poles. The output cuts
are separate: at `a=2,b=d=1,x=0`, prescribe `z` by `u=2` in the numerator
letter. This puts `Log[1-u]` on its slit while the original log and the
other letter are regular. Conversely, at the same coefficients choose
`z` so that the original log argument equals `-1`; its log then fails
while both auxiliary logs are off their cuts.

Tan and Cot require complex-valued letters in these
rules; the ledger does not claim real interpretations for them. When the
parameters and evaluation point are real, `tan_log_letters_on_real_axis`
and `cot_log_letters_on_real_axis` show that the written direct letters
both have unit modulus and cannot reach `1` at a regular input. Thus the
complex formula has no additional output cut on that real source domain.
For Tanh and Coth these direct traces still require the output chart and
nonzero constant term of the exponential numerator.

`check_exponential_work.py PATH_TO_WORK_JSON` matches all 16 designated E
inputs to the written direct rules and checks the first applicable rule
in file order on the tested coefficient specializations. These exercise
the Tanh reflection, Coth complementary and monomial cases, and Tan/Cot
monomial numerators. Symbolically undecided sign selectors are not
assumed true; the pointwise analytic guards are checked separately.
It checks every surviving exponential-log child against §3.5 and every
polylogarithm child against §8.8, including the drop in weight, the unchanged
letter, the rise in polylogarithm order, and the absence of a residual at
order zero. It compares the evaluated rules from both the raw and converted
tables (rows 14/7 in §3.5 and 25/21, 26/22 in §8.8). The run gave 42 written
matches, 28 released logarithm steps, 33 weighted polylogarithm steps and
28 unweighted endings. This is a literal check of those paths, not a dispatch
replay or an analytic domain check.

### Monomial Tan and Cot numerators

When `a+b*I=0` for Tan or `a-b*I=0` for Cot, the direct numerator
letter would divide by zero. Reflect the slope and the intercept,
without rewriting the original logarithm `L`. The reflected numerator
letter is identically zero. Set `k=-2*I*d` and `v=-Exp[-2*I*(c+d*x)]`
for Tan, or `v=Exp[-2*I*(c+d*x)]` for Cot. The unweighted rule returns
`x*(L+Log[1-v])+PolyLog[2,v]/k`. The weighted rule returns
`V*(L+Log[1-v])-Int[(e+f*x)^m*Log[1-v],x]`; this single residual follows
the same released ladder. There is no regular real specialization of
these selectors: with real coefficients, `a+b*I=0` or `a-b*I=0`
forces both coefficients to vanish.

- For Tan take `a=-I,b=d=1,c=x=0`: the source argument is `-I` and
  `v=-1`. For Cot take `a=I,b=d=1,c=Pi/4,x=0`: the argument is `1+I`
  and `v=-I`. For the weighted rules take `e=f=1,m=2` at these points.
- Adding `1` to `a` in either example leaves the source regular but
  the reflected numerator is no longer zero, so dropping it gives
  the wrong derivative. If the other coefficient vanishes as well,
  then `a=b=0` and there is no source logarithm.
- Setting `d=0` in either witness makes the unweighted formula divide
  by zero. The weighted identity is still local at zero slope; the
  released constant-factor route, not the polylogarithm ladder, then
  handles its residual. The exclusions for zero `f`, nonintegral
  weights, and variable coefficients are the same as for the direct
  weights.
- With the witness coefficients and `x=0`, take `c=Pi/2+I*Log[2]/2`
  for Tan or `c=I*Log[2]/2` for Cot. Then `v=2` lies on its output cut
  while the source arguments are `2*I` and `-2*I`, respectively.
  Moving instead to a source pole makes `v=1`. The source logarithm
  cut is independent: take `v=1-I` for Tan or `v=1+I` for Cot, with
  `c` chosen by the corresponding exponential equation. Both source
  arguments then equal `-2`.

### Reflected Tanh slope

At `a-b<=0`, the reflected extension patterns are tried before the
direct Tanh patterns. They match the original head and weight, not a
rewritten input. The returned exponential is literally
`Exp[2*(-c)+2*(-d)*x]`, with letters `u=-(a-b)*z/(a+b)` and `v=-z`.
This reverses the slope in the unweighted answer and both weighted
children. In those children §3.5 rule 7 and §8.8 rules 22 and 21
match intercept `-2*c` and slope `-2*d`; their selectors do not require
positive exponential slope. The equality case `a=b` is included: its reflected numerator letter
is zero: `Log[1]` reduces to zero before the residual is integrated,
and `PolyLog[2,0]` reduces to zero in the unweighted formula. No undocumented
reflection step is used.

At `a=1/2,b=d=1,c=x=0` the original log is positive-argument, the
direct `u=3` is on the dilogarithm cut, and the reflected `u=1/3` is
regular. Taking `e=f=1,m=2` gives a weighted witness. Without the
selection the reflected output can fail instead of the direct one:
`a=1/2,b=-1,d=1,c=x=0` is regular but has reflected `u=3`. If
`a=-b=-1` and `c=i*Pi/4,x=0,d=1`, the original complex log is off
its cut, but the reflected letter would divide by zero; the direct
numerator is then constant and the direct formula is available.

### Complementary Coth charts (52583 and 52607)

For both unweighted Coth inputs the complementary patterns match the
written `Log[a+b*Coth[c+d*x]]` directly. With `k=2*d`, `v=z`,
`Bv=Log[(1-v)^2]/2` and `Dv=(PolyLog[2,1-v]+Log[v]*Bv)/k`, they
return `x*(L-Bu+Bv)+Du-Dv`. If the constant ratio `(a+b)/(a-b)`
is positive the numerator uses the same complementary formula for
`Bu,Du` with letter `u`. If the ratio is nonpositive, the numerator
is `Bu=Log[1-u]`, `Du=-PolyLog[2,u]/k`. No `Int` remains. Since
`v` is positive over ℝ and distinct from `1` wherever the original
coth is regular, its complementary dilogarithm is on the real chart
on both intervals. The square inside the log is part of the answer,
not a local simplification assuming a sign for `1-v`.

- For two complementary letters take `a=3,b=d=1,x=0,c=±1`.
  For a complementary denominator alone use `a=d=c=1,b=2,x=0`.
- `a=1,b=2,c=d=1,x=0` fails the positive-ratio selector: the
  result with two complements has a negative numerator letter and
  the wrong real log and dilogarithm domains. `a=3,b=c=d=1,x=0`
  fails the nonpositive selector: the direct numerator lies on its cut.
- With `a=b=1,c=1,x=0,d=1`, the written log remains regular but
  `u` divides by zero. A zero `d`, with regular constant coth,
  would make the returned quotient by `k` undefined.
- At a real coth pole `c+d*x=0`, the denominator letter becomes `1`.
  Away from a pole, `u=1` instead makes the original log argument zero.
- On the complex charts, choosing `z=-1` (`c=i*Pi/2,x=0`) puts
  `Log[z]` on its cut even at a regular original log. Choosing
  `z=1+i` instead puts `(1-z)^2` on its cut. For the positive
  numerator ratio `2`, `z=(1+i)/2` isolates the same failure in the
  numerator square. These points can use the direct forms when
  their direct letters are off the cuts.

If `a=b`, the reflected Coth pattern has no numerator letter left.
It uses `v=Exp[2*(-c)+2*(-d)*x]` and returns `x*(L+Bv)-Dv`, now
with `k=-2*d`. For `a=b=d=c=1,x=0` this is a regular real and
complex example. Changing `a` to `2` invalidates the simplification:
both numerator and denominator letters are then present. A zero
`a+b` at `a=b` makes the original log argument zero. The real
coverage theorems show that the two Tanh orientations and the three
unweighted Coth forms cover their respective regular real inputs
at nonzero slope, including this monomial numerator case.

### Reflected Coth chart, also without a constant

The Coth rules above need a constant `a` in front of `b*Coth[c+d*x]`,
so none of them matches `x*Log[Coth[a+b*x]]`. The two reflected rules
have an optional constant and come after the others. With
`v=Exp[2*(-c)+2*(-d)*x]` and `u=(a-b)*v/(a+b)`, the source is
`(a+b)*(1-u)/(1-v)`, and the formulas are those of the reflected Tanh
chart with these letters. They need `a+b≠0` and no condition on a
sign, so that `Log[b*Coth[c+d*x]]` with a symbol `b` is included.

Over ℝ the result is defined where `u<1` and `v<1`.
`coth_log_reflected_chart_real` shows that these are all regular points
of the source if `a-b≤0<a+b`, which includes `a=0<b`. For `a=0`
and `b<0` the source is real only where `v>1`; the statement over ℝ
says nothing there, and over ℂ these points lie on the cut of
`Log[1-v]`.

### Local coverage and written dispatch

`weighted_tanh_log_cover_real` uses the written direct and reflected
Tanh orientations, and terminates each weighted child by the released
order ladder. It covers every positive real source at nonzero slope
and nonconstant affine weight, including order zero.

For a regular complex source, `weighted_tan_log_cover_complex`,
`weighted_cot_log_cover_complex`, `weighted_tanh_log_cover_complex`,
and `weighted_coth_log_cover_complex` prove that local chart choices
terminate. The Coth argument is also proved separately over the reals
in `weighted_coth_log_cover_real`. The proof freezes each reciprocal
choice independently and retains the original source logarithm. In
terms of `P=A^m`, take `V=A^(m+1)/(f*(m+1))` and

```
H = (A^(m+2)/(f*(m+2)) - e*V)/f
```

so `H' = x*P`. For a nonunit letter `w` of slope `k`, take `W=w` on the
direct chart or `W=1/w` on the reciprocal chart. The slope of
`Log[1-W]` equals that of `Log[1-w]` on the direct chart; on the
reciprocal chart its derivative is `-k*w/(1-w)-k`, which does not
require the original auxiliary logarithm to be defined there. Let
`nu` be `0` or `k` respectively. With a monomial slope `mu` and the two
choices `W1,W2`, the local primitive is

```
V*(L-Log[1-W1]+Log[1-W2]-(mu+nu1-nu2)*x)
  + (mu+nu1-nu2)*H + D_m[W1]-D_m[W2]
```

Use each chosen letter's slope (`k` or `-k`) in its `D_m`. A zero
letter contributes zero and needs no division by the letter. A
monomial numerator contributes its slope and no numerator letter.
The written complex results use fixed direct/direct, direct/reciprocal,
reciprocal/direct and reciprocal/reciprocal letters, in that order. The
source pole and the three slit tests are result conditions, not selectors
of `Int`. `conditional_exp_chart_cover` proves that at least one of the
four results is available when the constant numerator coefficient does
not vanish. The result uses the equivalent correction `−(nu1−nu2) J`,
where `J'=V`, instead of the two terms involving `x` and `H`. Its
reciprocal exponential is written with negative rate so the corresponding
released log and polylogarithm rows can close the residual. The trace
checker exercises 24 log steps, 24 degree-lowering polylogarithm steps,
and 24 unweighted endings on these alternate charts.

The monomial numerator (`a−b η=0`) instead uses the reflected rate `−k`.
The reflected numerator is constant after division by the reflected
denominator, so only the denominator letter remains. Its direct and
reciprocal charts jointly cover this case (`conditional_exp_monomial_chart_cover`),
including the weighted case. Independent real proofs for the positive
source Tanh and Coth families do not use the complex implementation.
There is no typed real Tan/Cot rule or projection of a complex result.

For Coth, `a=1,b=2,c=1,x=0` cuts only the direct denominator;
`a=−3,b=−2,c=−1/2,x=0` cuts only the direct numerator; and
`a=3,b=1,c=1,x=0` cuts both. The original logarithm is regular in
all three examples. With `d=e=f=1,m=2`, the same tests exercise the
weighted results. An original source cut still excludes the chart (for
example, `a=−3,b=1,c=1`), and `c=0,x=0` is a Coth source pole even if
a subsequent simplification erases a pole factor. At a zero numerator
letter, its reciprocal is undefined even though the source is regular:
for Tanh take `a=1,b=−1,c=x=0`. The direct orientation permits this
case. The reciprocal of the denominator letter never divides by zero
because that letter is a nonzero exponential.

`ExponentialPolynomialCoverage.lean` lifts these proofs from affine
powers to arbitrary polynomial weights by the finite monomial expansion
and linearity. A constant argument (`b=0` or `d=0`) uses the polynomial
primitive times the value of the original log. In particular a nonzero
stationary complex argument can be on the principal cut without requiring
a derivative on that cut. A written source pole is still excluded.
This extends the coverage theorems, not the syntactic `.m` patterns.

`check_formulas.py` differentiates the written direct and reflected
answers through degree three and the three written complementary Coth
answers, including complex perturbations. It also checks the local slope
correction at points with two reciprocal choices and at a monomial
numerator. These checks do not substitute
for the Lean proofs or add any steps to the `.m` traces.
