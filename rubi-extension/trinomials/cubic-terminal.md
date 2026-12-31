# The real cubic terminal with a conjugate pair

`CubicChart.lean` starts at the reduced differential, with
`W² = c (u-r) ((u-α)²+β²)`, `c ≠ 0`, `β ≠ 0`. Put `h = √((r-α)²+β²)`,
`q = c h/|c|`, `g = √(|c| h³)`, and `k = (1-q(r-α)/h²)/2`. Then
`0 < k < 1`, `u = r+q w²`, and the signed sheet is `g w H`, with
`H = √((1+w²)²-4kw²)`. Thus `du/W = (q/g) 2 dw/H`, with the latter
expression regular at `w=0`. A nonbranch pole at `u=0` gives
`s = -r/q ≠ 0`. The reduced primitive is

```
(q/g) ((h₀+r h₁) F + q h₁ V + (h₂/q) Jₛ),
F = EllipticF[φ,k], V = 2 sin(φ) K/(1+cos(φ)) + F - 2 EllipticE[φ,k],
φ = 2 atan(w), K = √(1-k sin²(φ)).
```

Omit the pole term if there is no pole. The four rule guards partition
`s ≠ 0` when `0 < k < 1`, as `CubicTerminals.pole_conditions_partition`
checks directly on the written guards. All six rules are terminal; they introduce no
residual integral. The translated expressions, conditions, and parameter
lists have been checked against the Lean rules. The rules are real
fallbacks; the complex path keeps the factor handoff and does not use a real
sign selector or this real logarithm. No released terminal is replaced.

For `s>0`, `s≠1`, write `n=(1+s)²/(4s)`, `l=(1-s)/(1+s)`,
`v=√(n-k) sin(φ)/K`, `z=cos(φ)`, and `R=1-(k/n) sin²(φ)`. The logarithm
uses `(R(1+v)²+(z+l v)²)/((z-l v)²+R(1-v)²)`. Here `R>0`, and neither
sum of squares can vanish except at `z=l`, the actual pole. In particular,
`w²=1/s` has no artificial singularity. The argument equals 1 at `w=0`.

## Condition witnesses

At `k=1/2`, the first and second moments apply at `w=0`, and each pole rule
applies there for `s=-1,1,-2,2`, respectively. The `s=2` rule also applies
at the reflected point `w=1/√2`. The cubic construction requires `c≠0`
(the scale would vanish otherwise) and `β≠0` (take `r=1, α=0, β=0, c=1`;
then `k=0` and the cubic has a double root).

- `k<1`: at `k=1,w=2` the source radical is nonzero, but `2 atan(2)`
  crosses `π/2` in `EllipticF`, so the written result is not defined.
  This example works for all six rows, using the same four pole parameters
  as above.
- For `s=-1` the `k>0` guard cannot be omitted (`k=0` gives `0/0`
  in the arctangent term). The negative case needs `k>n`, not `k>0`: for `s=-2,k=-1/16`
  the formula still applies, while at `k=n=-1/8` the same denominator
  vanishes at a regular point.
- Dropping either equality `s=±1` admits `s=2,k=1/2,w=0`; the
  specialized primitive has derivative `-2/special_s`, not `-2/s`.
- Dropping either strict sign guard admits `s=0,k=1/2,w=1/2`; the
  source is regular and the characteristic is undefined. Dropping either
  exclusion `s≠±1` admits respectively `s=-1` or `s=1`, where the displayed
  general formula has a zero denominator.

## Quartic examples for all four pole guards

`CubicExample.simple_pole_examples` checks the source
`x²/(√(1+e*x²) √T(x²))`, where `T(t)=β²/e²+(2β²/e)t+(e²+β²)t²`.
For `e≠0` and `β>0` the reciprocal chart has `C=-1`, `r=α=e`,
height `β`, and `s=e/β`. The reciprocal numerator is already
`1/(2e)-1/(2u)`, so no repeated-pole step is needed. With `β=1` and
`e=-1,1,-2,2`, the respective pole guards all occur on the quartic
source domain (for example at `x=1/2`); the derivative theorem also
covers `x=0`. These are chart examples, not a claim about the priority
of the released rules for their integrands.

## One reduced differential with a positive pole

Take `x²/(√(1+x²) √(1+x⁴))`. Set `t=x²`, `u=1/(1+t)` and
`W=u² x √(1+t) √(1+t²)`. Then

```
W² = (1-u)(1-2u+2u²),
x² dx/(√(1+t) √(1+t²)) = (1/2 - 1/(2u)) du/W.
```

There is nothing to subtract by Hermite reduction: the only pole is simple
and nonbranch. In the cubic formula use `c=-2`, `r=1`, `α=β=1/2`,
`q=-1/√2`, `k=(1+1/√2)/2`, and `s=√2`. The signed coordinate
`w=x √(√2/(1+x²))` is regular at zero and has `w²<s` everywhere.
The primitive is `(q/g)(F/2 - Jₛ/(2q))` with the positive case above.
The identity of differentials follows from `u=1+q w²` and the signed
sheet; at zero the pulled-back differential has value zero because the
coefficient `1/2-1/(2u)` vanishes there.

## Work problem 38349 on an unsplit real instance

For `Sqrt[d+e*x^2]*Sqrt[a-c*x^4]`, take `d=e=a=1` and the printed
coefficient `c=-1`. This deliberately selects the conjugate-pair chart,
not the real factor handoff. The source `Sqrt[1+x²]*Sqrt[1+x⁴]` is
regular for every real `x`.

1. Put `u=1/(1+x²)` and `W=u²*x*Sqrt[1+x²]*Sqrt[1+x⁴]`. Then
   `W²=P(u)=(1-u)*(2*u²-2*u+1)`. In this variable the numerator of
   `du/W` is `R(u)=-1/u+1/u²-1/(2*u³)`.
2. The shared nonbranch reductions at `u=0` give
   `A(u)=1/(4*u²)+1/(8*u)` and leave `-1/4+u/8-3/(16*u)`.
   Indeed `R - (P*A' + P'*A/2)` equals that remainder. Use `W*A(u)`
   as the algebraic part of the primitive.
3. The cubic parameters are `C=-2`, `r=1`, `alpha=beta=1/2`,
   `L=1/Sqrt[2]`, `q=-L`, `g=Sqrt[2*L³]`, and
   `k=(1+1/Sqrt[2])/2`. Put `w=x/Sqrt[L*(1+x²)]` and
   `theta=2*ArcTan[w]`. The pole selector uses `s=Sqrt[2]>1`, hence
   the positive third-kind rule. Denote its result at `w` by `J(w)`
   and the first and second moment results by `F(w)` and `E₂(w)`.
   The whole primitive is
   ```
   W*A(u) + (q/g)*(-F(w)/8 + q*E₂(w)/8 - 3*J(w)/(16*q)).
   ```
   The chart gives `w²<s` at every finite `x`. The signed coordinate
   and the algebraic term are regular at `x=0`. The `signed_kernel`
   identity recovers the derivative there without dividing by `x`.

The example uses the existing moment and third-kind terminals; the
quadratic branch factor is not split into nonreal linear factors during
reduction. `test_trinomial_written_primitives.py` reads the six written
terminal expressions and differentiates their results at 60 decimal digits.
For 38349 it composes the two written moments and the positive-pole
result with the supplied Hermite correction, including at zero. For the
pole selectors it checks the guards on prescribed bindings and the
result on both sides of the pole when present. It does not run the
full matcher or compute the Hermite decomposition.

## Written normalization rule

`ReciprocalCubicReal` uses `tau=-d/e`, `C=-d*T(tau)`, and the cubic
`P=C*(u-r)*((u-alpha)^2+beta^2)` at `u=e/(d+e*x²)`. The residual is
`N(u)/Sqrt[P(u)]`, with multiplier `x/Abs[x]`. The shared reducer sees the
cubic and all three possible pole factors *before* the elliptic change of
variable. On the generic source power domain the monomial base is nonzero,
so this reciprocal map is noncritical. The signed analytic identity above
covers the regular center of a simplified integrand without using this
reciprocal substitution at its critical point.

- `a=c=d=e=f=1`, `b=0`, `m=0`, `p=q=1/2`, `x=1` satisfies every
  guard; this is also a point of the worked unsplit instance above.
- Without the strict discriminant guard, `a=c=1`, `b=3` has a positive
  source at `x=1` but makes the constant `beta` root nonreal. At
  `a=c=1,b=2,d=e=1` the reciprocal anchor is a double root and the
  formulas for `alpha,beta` divide by zero.
- With `d=0,e=1` the source in the witness is defined at `x=1`, but `r`
  divides by zero. With `d=1,e=0` the source is still defined and `tau`
  divides by zero. They use different normalizations.
- The three integer conditions are for rational reduction, not arbitrary
  exponent simplification. In the witness change `m` to `1`, `q` to
  `1/3`, or `p` to `1/3`, one at a time. The corresponding divisor in
  the cubic numerator is respectively `tau+1/u`, `e/u`, or
  `T(tau+1/u)`. Its simple zero or pole with fractional order prevents
  this residual from being a rational numerator.

When `e=0`, `ConstantBinomialReal` retains the constant `d^q` on its
source domain. It substitutes `u=x²`, with multiplier `x/Abs[x]` and
residual `((f²)^j * u^j * d^q * T(u)^l)/(2*Sqrt[u*T(u)])`. The cubic
is factored with a branch point at `u=0`. As for the reciprocal chart, the
written rule calls the reducer before changing to the Legendre variable. For `a=c=d=f=1`, `e=b=m=0`, `p=1/2`,
`q=1/3` and `x=1`, the guard holds and `q` need not be a half order.
If only `e` is changed to `1`, the discarded factor `(1+x²)^(1/3)` is
no longer constant. The discriminant guard is needed for the same
constant square root as in the nonconstant chart. An odd `m` or
`p+1/2` of order `1/3` need not give a rational numerator in `u`.

`CubicNormalization.hermite_terminal` composes a supplied decomposition with
the cubic terminal. The correction uses the signed sheet, so this composition
also works at a regular source point mapping to the real branch point.
`CubicExample.unsplit_double_radical_example` checks the decomposition and
composed derivative for the unsplit instance of 38349 above, for every real
`x`. This checks the handoff for a supplied correction; it is not a rule that
computes the correction or a proof of family-wide dispatch.

The written reciprocal numerator exposes the three finite factors. With
`j=m/2`, `k=q+1/2`, `l=p+1/2`, and `B=(u-alpha)^2+beta^2`, it is a
constant times `(u-r)^j * B^l * u^(-(j+k+2*l))`. Lean checks this
identity and that the cubic is nonzero at `u=0`. In particular `u=0`
is a possible nonbranch pole, not part of the quadratic to be reduced. `CubicDenominator.reciprocal_denominator_at_center`
checks that the input fraction has no pole at `u=r` when `j≥0`: the
exponent of `u-r` in the denominator is zero and the other two factors
do not vanish there. Applying the reduction at this regular source point
needs the numerator identity before division by the sheet `W`.

`CubicPolynomial.reciprocal_data` certifies the polynomial input to the
shared reducer: the quadratic branch factor is monic and irreducible, the
cubic is squarefree, and its value at zero is nonzero. The pole selector's
constant is `s=e/(Abs[d]*L)` by `reciprocal_pole_parameter`; its strict sign
is therefore the sign of the original binomial slope. The exceptional
magnitudes still use their two separate `s=±1` rules.

## Written charts for the reduced moments

The real chart rules substitute `w=Sqrt[(u-r)/q]` on the positive square-root
sheet. Center the reduced linear coefficient as `h₀+h₁u = (h₀+r h₁)+h₁(u-r)`.
For numerator `1`, `u-r`, and `1/(u-v)`, the multipliers are respectively
`q/g`, `q²/g`, and `1/g`. The residuals are the first, second, and third
Legendre kernels from the terminal rules above. The pole chart sends the
nonbranch pole to `s=(v-r)/q`, and its guard `v != r` rules out a branch pole.
These statements are chart substitutions, not Hermite steps.

`CubicChart.positive_sheet_polynomial` proves coverage of every reduced
polynomial moment on the positive sheet. `positive_sheet_with_pole` proves
the corresponding coverage when a simple nonbranch pole is present: on
the full source domain it selects one of the four cases and differentiates
the resulting primitive back in the cubic variable. These theorems start
at the reduced coefficients; they do not claim coverage of the upstream
matching and reduction stages.

At `lead=1, r=0, alpha=0, beta=1, u=1` the first and centered charts
apply with `q=g=1`, `k=1/2`. With `v=-1` the pole chart also applies and
feeds the `s=-1` rule. If `v=r=0` at this point the original pole integrand
is regular, but the chart would give `s=0` and no third-kind terminal;
that input needs branch-pole reduction instead. For all three chart rules,
without `beta != 0`, take `lead=1, r=0, alpha=1, beta=0, u=2` (and
`v=-1` in the pole case): the radical is strictly positive, but the chart
has `k=1` and its residual is outside the terminal guards. Zero leading
coefficient needs no explicit chart guard: the input division is nowhere
locally defined in that case.

## Shared reducer integration check

`HermiteHandoff.lean` checks the noncentral reciprocal and constant-binomial
charts against the shared `CubicHermiteReduction` module. The reciprocal
proof uses `u-r`, the monic irreducible quadratic, and `u` as its three
possible denominator factors. In the constant-binomial proof both factors
are branches, so each proper numerator vanishes after reduction. These
checks only compose the shared theorem; they do not implement a reducer.

At the regular original center `x=0`, the signed sheet vanishes in the
intermediate cubic variable. The shared theorem is applied on an open
positive piece. Its fixed correction gives a denominator-cleared
polynomial identity. At the simple real branch root, a genuine pole of
order `n>0` would leave a pole with nonzero coefficient proportional to
`1-2n`, contrary to regularity of the input and the residual. Canceling
common factors therefore gives a correction regular at the branch root.
`reciprocal_primitive_on_domain` and `constant_binomial_primitive_on_domain`
use the undivided identity there and the shared reduction elsewhere.
This closes the real differential in Lean; the written normalization
still emits a residual integral and relies on the shared Rubi reducer.

## Signed simple-pole chart for the unweighted quotient

The written rule `SignedSimplePoleReal` sends `sqrt(D)/sqrt(T)` to the
third-kind kernel `2/((w^2-s)*sqrt((1+w^2)^2-4*k*w^2))`, with multiplier
`-e/(2*g)` and `w = sqrt(e^2/(abs(d)*L))*x/sqrt(D)`, where
`L = sqrt((r-alpha)^2+beta^2)`. `SignedUnweighted.rule_holds_real` checks
the pattern, all five guards, and the substitution on the regular real
domain. The derivative of `w` is nonzero even at the center when `d>0`.
The reciprocal substitution into the positive sheet, by contrast, has
zero derivative there. The normalized modulus satisfies `0<k<1`, and
`s=-r/qchart` is nonzero, so exactly one written pole rule applies.

For work problem 37893 on the unsplit real locus, the numerator is already
`-e/(2u)`. The primitive is `-e*J(amplitude(w))/(2*g)`. The pole is outside
the image of every regular source point since `u=e/D` is nonzero. The
exact derivative is `unsplit_binomial_over_quartic` in `CubicExample.lean`
(also allowing nonzero `b`). For the written work integrand take `a=d=1,
c=-1`, and either `e=1` or `e=-1`; these give the strict positive and
negative cases. The Python check differentiates both primitives on both
sides of and at the regular origin.

Guard witnesses use the coefficient signs of the rule (`T=a+b*x^2+c*x^4`).
With `a=c=d=e=1, b=0, x=1`, the rule applies for `q=1/2, p=-1/2`.
Changing only `q` to `0` or only `p` to `1/2` changes the source value there
but not the written primitive's derivative. With `d=0` at that point the
source is regular but `r=e/d` is undefined. With `e=0`, the source is also
regular but the anchor `-d/e` is undefined. With `b=2` and the other
coefficients still one, the source is regular at `x=0`, but `T(-d/e)` in
the quadratic coefficient formulas is zero (here `T` is viewed in `x²`).

A general rational numerator still has to be reduced in `u` before the
signed pullback. This one-pole rule does not replace the shared reduction.

### Weighted literal reciprocal chart

`ReciprocalLiteralCubicReal` matches `a+c*x^4` directly and sends its two
half-integral orders and even weight to the same whole-quadratic cubic
kernel as `ReciprocalCubicReal`. Its factor of `x/Abs[x]` converts the
positive cubic square root to the source sheet on either side of zero.
For example, work 38350 at `a=c=d=e=f=1` (using the signed coefficient
of `x^4`) has `u=1/(1+x^2)`, `Q=(u-1/2)^2+1/4` and numerator
`-Q/(u^2*(1-u))` over `Sqrt[-2*(u-1)*Q]` before shared reduction. The
replay checks this substitution's derivative identity on both sides of
zero, including at other work orders with positive and negative weights.

For the discriminant guard, changing `c` to `-1` keeps the source
regular at `x=1/2` but leaves no real height. Taking `d=0` leaves the
source regular there but makes `e/d` undefined; taking `e=0` makes the
anchor `-d/e` undefined. The orders are dispatch guards: at `m=1`,
`q=0`, or `p=0` (changing one at a time) the intended rational
numerator may contain a square root of the linear branch, the pole at
zero, or the quadratic branch, respectively. These are not squares of
rational functions because they have a simple zero or pole. The shared
cubic reducer requires a rational numerator.

If `e=0`, ordinary constant extraction leaves `(f*x)^m*(a+c*x^4)^p`.
`ConstantBinomialLiteralReal` matches that remaining integrand without
requiring a vanished summand. It exposes a cubic with branch at zero
and whole quadratic `u²+a/c`, with no nonbranch factors. For work 38350
specialized to `D=2`, `a=c=f=1`, remove the constant `Sqrt[2]`;
the residual after `u=x²` is `(1+u²)/(2*u*Sqrt[u*(u²+1)])`.
The sign multiplier is again `x/Abs[x]`. If `d=0` instead and `e=2`,
`ZeroInterceptLiteralReal` leaves `Sqrt[1+u²]/(u*Sqrt[2])` with the same
sign multiplier. Both substitutions are checked on both half-axes.

For the constant rule, `a=-1,c=1,x=2` has a regular source but the
height is not real. Odd `m` or `p+1/2` nonintegral can leave an extra
radical in the numerator, so neither can be admitted to rational
Hermite dispatch. The zero-intercept guards are the same as in
[the general conic chart](conic.md#zero-intercept-in-a-real-half-order).

### Example: a pole at the whole quadratic branch

For work problem 37902 take `D=1+x²` and `T=1+x⁴`. Then
`u=1/D`, `Q=(u-1/2)²+1/4`, `P=-2*(u-1)*Q`, and the normalized
numerator is `N=-u²/(4*Q)`. The conjugate roots are never used separately.
The whole-quadratic pole correction is `A=u/(4*Q)`; the exact identity
`N=P*A'+P'*A/2-1/2+u/4` demonstrates that it leaves no nonbranch pole.
After centering the remainder at `r=1`, the coefficients of `1` and
`u-r` are `-1/4` and `1/4`.

With `q=-1/Sqrt[2]`, `g=Sqrt[2*(-q)^3]`, `k=(1-q)/2`, and the signed
coordinate `w=x*Sqrt[u/(-q)]`, pull back those two moments using the
written first- and second-kind terminal expressions. If `F` and `E`
denote the two normalized primitives at `w`, the result is
`A(u)*W+(q/(4*g))*(-F+q*E)`, where `W=u²*x*Sqrt[D*T]`.
`CubicExample.lean` proves its derivative at every real `x`, including
zero. The numerical replay evaluates the written terminal expressions
on both sides and at zero; it supplies the checked correction above and
does not claim that Rubi selects a shared reduction rule.

### Literal quartic in the signed pole rule

`SignedLiteralSimplePoleReal` handles `a+c*x^4` without an optional
quadratic term. It specializes the same signed chart with `b=0` and
retains the original regular center. For work problem 37893, use
`a=9,c=16,d=1,e=±1` in the plus-sign convention of the rule. Then
`len=3/5`, `k=(5+3*e)/10` and `s=5*e/3`. More generally, the literal
chart has `s²=1+(c/a)*(d/e)²` by
`CubicNormalization.reciprocal_literal_pole_magnitude`. Thus only the
strict positive and negative rules can occur on this chart; the two
unit-pole rules are still needed for general trinomials.
`SignedUnweighted.terminal_conditions` proves that the normalized residual
and the written pole body have the same value at the image and that
exactly one terminal guard holds. The replay matches the literal
normalization and checks the resulting kernel against the exact written
pole pattern and guard. It differentiates the written terminal after
pullback on both sides of zero and at zero. No Hermite step is required
for this quotient.

The order, `d!=0`, and `e!=0` witnesses just above already have `b=0`.
For the literal discriminant guard take `a=d=e=1,c=-1,x=0`. The original
quotient is regular but `a+c*(-d/e)^2=0`, so its proposed chart is undefined.
For `FreeQ`, replace `a=9,c=16` by `a=9*(1+x^2),c=16*(1+x^2)` in the
positive-`e` instance. The chart coordinate, modulus and pole do not
change, but the outside factor acquires `(1+x^2)^(-1/2)`. Differentiating
that factor introduces a nonzero term on a punctured interval near zero.
