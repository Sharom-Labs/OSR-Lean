# Composed binomial powers (§1.1.5.2): extension plan

The section number is the corpus label, not a file in the pinned Rubi
4.17.3.0 release. Rule numbers below are the `(section, rule)` keys in
[`data/rubi-release-rules.tsv`](../../data/rubi-release-rules.tsv), not
numbers assigned to the proposed rules. This is a plan, not a replay of
Rubi downvalues or a claim that the terminals already cover all parameters.

## Inventory and first route

Use `X=x^n`, `W=c+d X`, `U=W^q`, `T=a+b U`, `M=(e x)^m` (`e=1` when
unscaled). For the square-root family write the source as
`x^m (C+D sqrt(A+B x²))^p` instead. Counts are disjoint: the table assigns
a path to each of the 46 work inputs, not a claim about all specializations
of its symbolic parameters. The numerical check uses no reference answers.

| Path | Input orders | Count | Work IDs |
|---|---|---:|---|
| L | `n=1,q=-1`, unaligned symbolic `m` | 1 | 25038 |
| S1 | `n=2,q=-1`, `k=(m+1)/n=2,0,-1,-2` | 4 | 25190, 25192–25194 |
| S1 | `n=2,q=1/2`, `k=-1,-2` for `p=1/2`; `k=-1` for `p=-3/2` | 3 | 25225, 25226, 25261 |
| Q | Square root, even `m`: `p=1/2` | 5 | 25227–25231 |
| Q | Square root, even `m`: `p=3/2` | 2 | 25238, 25239 |
| Q | Square root, even `m`: `p=-1/2` | 3 | 25252–25254 |
| Q | Square root, even `m`: `p=-3/2` | 5 | 25262–25266 |
| Q | Square root, even `m`: symbolic `p` | 5 | 25272–25276 |
| S1 | symbolic `n,q=-1`, `k=0,3,2,0,-2` (first unscaled) | 5 | 25313, 25329, 25330, 25332, 25334 |
| S2 | symbolic `n,q=-2`, `k=0` | 1 | 25338 |
| S+ | symbolic `n,q=3/2`, `k=3,2,1` | 3 | 25340–25342 |
| S1 | symbolic `n,q=1/2`, `k=1,-2` | 2 | 25348, 25351 |
| S1 | symbolic `n,q=-1/2`, `k=3,2,1,-1` | 4 | 25352–25354, 25356 |
| S+ | symbolic `n,q`, `k=3,2,1` | 3 | 25358–25360 |

## What is already in the release

- **Power-variable substitution is already present.** §9.3 #37 takes
  `x^(m+1)` if `FunctionOfQ` recognizes the integrand without `x^m`.
  `FunctionOfExpnQ` requires integral ratios of powers, and for a negative
  rational substitution exponent refuses a positive source exponent. Even
  when `m=k n-1`, `x^n` is generally not an integral power of `x^(kn)` for
  `|k|>1`. #53 (`PowerVariableExpn[u,0,x]`) handles the literal `u/x`;
  its first monomial can supply even a symbolic `n`. So 25192 and 25313
  already have the substitution, not a missing zero-order rule. For 25332
  and 25338 a constant reciprocal scale can be pulled outside first; this
  still leaves the reciprocal *continuation*. #54 instead starts with
  integer `m`, uses the gcd, rejects gcd `=m+1`, and for nonpositive `m`
  excludes algebraic `u`. With symbolic outer `p`, `AlgebraicFunctionQ`
  is false, so #54 can send 25190, 25193 and 25194 to a linear inner base;
  do not describe these as missing negative gcds. In 25225, 25226, 25261,
  `p` and `q` are rational and `m<0`, so that same selector does stop it.
- **The literal derivative case is already present.** §9.3 #17 takes
  `DerivativeDivides[y,u,x]` before replacing `y` by the residual variable;
  with `y=W` this is the unscaled `k=1` case. #18 allows a weight only
  if it divides as a constant multiple of a power of that *same* `y`.
  For `c≠0`, `(W-c)^(k-1)` is not a power of `W` for `k≠1`.
  For weighted symbolic `n`, #37/#54 match a bare `x^m`, not `(e x)^m`;
  #54 also cannot establish `IntegerQ[k n-1]`. Neither a global
  `(e x)^m=e^m x^m` nor a constant quotient from `Simplify` may be
  assumed. Some `k=1` cases already reduce if the derivative quotient
  simplifies and the release terminal accepts the residual; especially
  distinguish the solved 25331 from 25348, 25354, 25360. The negative
  inner orders are not a failure of the chain rule, but they give a
  rational pole weight after making the inner power the variable.
- **Linear continuation.** §9.3 #52 (`FunctionOfLinear`) refuses a product
  with a nonzero monomial order in the variable; even after a power step,
  the shifted monomial is not generally proportional to the inner affine
  base. #38/#67 can remove rational fractional powers of an affine base
  (not a general symbolic `q`, nor a substitution for an inner reciprocal
  through `x^n` with symbolic `n`). These do not supply an unconditional
  conversion of a power of a quotient into a product. For 25038, even an
  affine change leaves two independent affine factors and a symbolic
  monomial order: route the normalized product to §1.1.1.3, not to repeated
  affine substitution. For S1 use the linear power, split-pole, rational
  and Gauss terminals (§1.1.1.1–1.1.1.3); for S2 also use §1.1.2.3 #58.
- **Odd `m+1`.** `gcd(m+1,2)=1`, and `u=sqrt(A+B x²)` on its own
  leaves the factor `(u²-A)^((m-1)/2)` with a sheet, not a rational monomial.
  §9.3 #56–#58 have Euler charts, but the exposed `EulerIntegrandQ`
  patterns require forms such as `(a x+b U^j)^p` or an accompanying
  power of a quadratic, not the nonzero *constant* term and an even
  monomial weight here. Use Q below with the quadratic-product release
  library, not a new elliptic head or a substitution that drops a sign.

These are source-level guard and residual diagnoses; dispatch and
subsequent normalization can differ in a running release. Preserve
productive release paths first. In particular the solved controls include
25030–25037 (integer monomial orders for L), 25191 (the immediate
`x dx` case), 25221–25224, 25232–25235, 25247–25250, 25257–25260,
25267–25271 (odd powers and `1/x`, don't send to Q), 25317–25328
(plain inner square or affine), 25331 and 25335–25337 (positive orders
with a reciprocal), and 25343–25345, 25349, 25355, 25361–25363 (nearby
zero/negative orders). These are source-shape comparisons to the solved
set, not reproduced release results. Match S at the outstanding residual
of an earlier substitution when it already fires (e.g. `t=x²`); a source
fallback before a refusal must not preempt a productive release rule.
After approval, compare all 325 solved inputs, examining both first
productive selector and terminal closure; rule placement alone does not
rescue a failed child returned by an earlier rule. No new failure head.

## Domains and notation for proposed paths

All parameters are constants in the integration variable. `P_z(s)` means
`s^z` with the written real or principal complex interpretation. On a
nonzero base, write **regular power** for: over ℝ, `s>0` or `z∈ℤ`;
over ℂ, `s∈S = ℂ\(-∞,0]` or `z∈ℤ`. This is the domain of the nonzero
power/logarithmic-derivative formulas below; when a literal nonnegative
integer power is used as a polynomial (including `x^0=1`) it also has
its ordinary interpretation at zero. Keep the source defined there under
its written interpretation; analytic continuation of a cancelled product
is not a new value of the source. All division bases must be nonzero;
all derivative tests are local. A square root of a **variable** is
positive over ℝ or on the principal slit over ℂ; these are the nonzero
regular root charts. Constants can be given algebraic root values.

In special-function arguments use `Off(z)` = `z<1` over ℝ or `1-z∈S`
over ℂ. Use this per argument (or the existing polynomial exception for
terminating binomial factors when no displayed quotient has a zero).
For a ratio `original power / normalized power` require both powers
regular and the denominator nonzero; the ratio is evaluated as written,
never globally replaced by a power of a constant. Real negative bases with
noninteger orders are not an implicit complex-to-real projection. For
simple logarithms use `Log[Abs[t]]` in ℝ, or the first of `Log[t]`,
`Log[-t]` whose argument is in `S` in ℂ.

## S — aligned substitution and its three routes

**Selectors:** `m+1=k n`, `k∈ℤ`, `n d≠0`; require regular source
powers (with the integer-polynomial endpoint exception above). For a
positive-real scale or integral `m`, set `E=e^m`, provided that power is
defined. Otherwise use the following local scale on a regular chart:

```text
E(x) = (e x)^m x / X^k         (x≠0, e≠0, X≠0).
I = E/(n d^k) · Subst[Int[(w-c)^(k-1) (a+b w^q)^p, w], w,W].        (S)
```

The weighted Euler derivative makes `E` locally constant, even when
principal arguments wrap. Example: `arg e=2.1`, `arg x=1.4`, `m=1/3`;
the product crosses the logarithm's argument convention while both
separate factors are individually off the cut. Do not use the quotient at
zero. For literal `n∈ℕ`, `k≥1`, `m=kn-1` and constant `E`, use the
polynomial identity for the Jacobian product at `x=0`; this is valid if
`W^q` and any powers in the chosen child are regular there. If `k≤0`,
`W=c` is a pole of this child; at `x=0` the unscaled weight already has
a pole. If `q=0`, `p=0`, or `b,d,n` vanish, dispatch to the released
constant/monomial path where the written expression is defined; do not
divide by them. For `a=0`, retain the original power or use an existing
locally constant power collapse, not a global power-of-power identity.

**S1 — the inner power itself.** If `q=1/j`, `j∈{1,-1,2,-2}`, put `u=U`.
On `W>0` (ℝ) or `W∈S` (ℂ) for fractional `q`, or `W≠0` for reciprocal
`q=-1`, the integer power `u^j` recovers `W` without taking a root of a
square. Use the single family

```text
I = E j/(n d^k) · Subst[Int[u^(j-1) (u^j-c)^(k-1) (a+b u)^p, u],u,U].  (S1)
```

`u≠0` where required by the displayed integer powers; `u^j≠c` for
`k≤0`. For `b≠0` use `t=a+b u` in the child and collect the rational
factor there, with `du=dt/b`. A Laurent/pole split in `t` has polynomial
terms, powers of `t` and terms `t^p/(t-h)^l` at nonzero poles `h`, with
`l∈ℕ_{>0}`. Drop zero coefficients; merge coincident poles **before**
dividing by root differences. In ℝ require real poles for this particular
split; if `p` is integral, the full child is rational instead; if `p` is
strictly half-integral and `t>0`, `s=sqrt(t)` yields a rational child.
Over ℂ factor the at-most-quadratic denominator with algebraic constants.
Use released rational continuations on their own conditions. The only
special-function pair needed for each nonzero pole when `p∉ℤ` is

```text
G(α,l,z) = 2F1(l,α;α+1;z)/α
Direct:      (-h)^(-l) t^(p+1) G(p+1,l,t/h)
Reciprocal:  -s^(l-p-1) G(l-p-1,l,h s),  s=1/t.                      (P)
```

These integrate `t^p/(t-h)^l`. Require a regular `t^p`, `t h(t-h)≠0`,
and the corresponding `Off`; the reciprocal uses a regular `s` (automatic
when `p∉ℤ` on these source charts). The lower-parameter resonance
`α∈ℤ_{≤0}` cannot occur for noninteger `p`. Both letters together cover
the punctured source here: a real ratio greater than 1 has reciprocal
less than 1, and a nonreal ratio is off both cuts. Terms at zero or
polynomial powers are just `t^(p+i+1)/(p+i+1)` or the log when the
exponent is `-1`, with the stated log charts. This is a reuse of the
binomial Gauss terminal, not a new general-purpose partial-fraction rule.

**S+ — positive lattice order, arbitrary inner order.** When `k≥1`,
expand `(w-c)^(k-1)` finitely. Let `Z=-(b/a)U`, `α_i=(i+1)/q`, and
`R=T^p/(1-Z)^p`. For `a q≠0`, regular `W^q,T^p,(1-Z)^p` on `W≠0`,
`Off(Z)`, and `α_i∉ℤ_{≤0}` for each nonzero coefficient, the result is

```text
E R/(n d^k) · Sum[i=0..k-1,
  binomial(k-1,i) (-c)^(k-1-i) W^(i+1)/(i+1)
      2F1(-p,α_i;α_i+1;Z)].                                          (S+)
```

The Gauss primitive uses the derivative of `W^q`; `W^(i+1)` is already
written in the source variable, so no principal `(W^q)^(1/q)` is introduced.
For `q=3/2`, the same route may instead use `v=sqrt(W)` and a polynomial
weight multiplying `(a+b v³)^p`, with the released weighted-binomial
terminal. Prefer S1 for its listed reciprocal integer orders; no division
by a resonant Gauss parameter. If a general `q` is negative rational and
causes resonance, keep that specialization with the release or open, not
with this formula. No reciprocal-argument Gauss chart is proposed for S+.

**S2 — reciprocal square at zero lattice order.** For `q=-2,k=0`,
`v=1/W`, `t=a+b v²`; then S becomes

```text
-E/n · Subst[Int[(a+b v²)^p/(v(1-c v)),v],v,1/W].
```

This is a pole at the reciprocal inner coordinate, not a power inversion
`W=1/sqrt(U)`. On the extra chart `1+c v≠0` for the split below, the child
has three terms:

```text
 t^p/(2(t-a)) dt
 + c · (a+b v²)^p/(1-c²v²) dv
 + c²/(2b) · t^p/[1-(c²/b)(t-a)] dt.                                  (S2)
```

Require `W≠0`, `1-cv≠0`, regular `t^p`; for the written split also `b≠0`.
Apply P to the first and last term; if their pole is zero use the
monomial terminal. For `c=0` omit the last two terms outright. The middle
is exactly §1.1.2.3 #58 (or its proportional degeneration). Its
normalized Appell chart uses `Z1=-(b/a)v²`, `Z2=c²v²`, and the
primitive `v F1(1/2;-p,1;3/2;Z1,Z2)·t^p/(1-Z1)^p` before multiplying by
`c`. Require `a≠0`, `Off(Z1),Off(Z2)` and the regular powers of that
ratio. If `a c²+b=0`, collect the two proportional factors and retain
their written powers until the existing proportional normalization applies. The pole at `v=-1/c` introduced by splitting is artificial;
where it or the Appell cut intervenes, do not advertise the split as a
closed result. Keep the unexpanded child there unless a released
alternative closes it. Example: `W=-c`, `c≠0`, `a,b>0`, `p=1/3`.

## Q — even weight at an inner square root

At `u=sqrt(A+B x²)`, the `u`-coordinate differential is
`u x^(m-1) du/B`. For even `m` the sign/phase in that odd power of `x`
would be lost by substituting a principal root of `(u²-A)/B`. Instead use
the signed conic chart with `r²=A`:

```text
h=sqrt(u+r), y=x/h, H=2r+B y², V=C+D r+D B y²,
I = 2 · Subst[Int[y^m (r+B y²) H^((m-1)/2) V^p,y],y,x/h].             (Q)
```

Require `B≠0`, even integral `m`, regular nonzero `u`, and a regular
root of `u+r`. In ℝ take `A≥0` and `r≥0`; in ℂ fix a square root `r`
with nonnegative real part (if purely imaginary, use the one with
nonnegative imaginary part). Then `u+r` is positive or in the right
half-plane, respectively, including when complex `A` is on the negative
real axis. The written outer `V^p` must be regular; `y≠0` for negative
`m`. Here `x=y sqrt(H)` with the **same** square root; `y` is signed at
zero, and there is no sign multiplier `x/sqrt(x²)` there. `x=0` with
`m≥0`, `A>0` over ℝ (or `A∈S` over ℂ), and regular outer base belongs
to this chart. For `r=0`, collect `H=B y²` into the monomial on the
chosen signed component (do not use the division by `2r` below).

Use released §1.1.2.5 for unweighted powers and §1.1.2.6 for weighted
powers, with the first, integer power on `r+B y²`; expanding it reaches
two quadratics at orders `m` and `m+2`. Use the existing three-binomial
continuations `QuadraticConic`, `RaiseMonomialPole`,
`LowerWeightedBinomialOrder`, `LowerMonomialDegree`, and the first-,
second- and third-kind terminals only when their own patterns and charts
match; e.g. collect repeated or zero-intercept factors first, and do
not direct a symbolic `p` to a half-order recurrence. For both symbolic
and half-integer `p` the released §1.1.2.3 #58 / §1.1.2.4 #66 Appell
terminal is the principal fallback for the two terms. In normalized
notation put `h0=(m-1)/2`, `V0=C+D r`, `Z1=-B y²/(2r)`,
`Z2=-D B y²/V0`, `J=H^h0 V^p/[(1-Z1)^h0 (1-Z2)^p]`. Then the
terminal value is

```text
2 J [r A_m(y) + B A_(m+2)(y)],
A_j(y)= y^(j+1)/(j+1) · F1((j+1)/2;-h0,-p;1+(j+1)/2;Z1,Z2).         (QA)
```

Require `r V0≠0`, `Off(Z1),Off(Z2)` and regular powers in `J`.
No denominator-parameter resonance for even `m`, including negative
orders. The normalized description keeps constant phases when a release
formula factors them out; reuse its existing Appell kernel rather than
adding a terminal for a fourth factor. A pole-power or proportional
specialization may finish earlier. `A<0` over ℝ with a real regular
source is not covered by this real-centered chart; the complex version
is not a real proof. Example: `A=-1,B=2,x=1,C=D=1,p=1/3`.

## L — nonlattice order on a linear reciprocal

For 25038 after release selectors and the integer/lattice route, put
`Z1=-d x/c`, `Z2=-a d x/(a c+b)`, `J=T^p/[(1-Z1)^(-p)(1-Z2)^p]`.
Normalize to the released three-linear-power Appell kernel (§1.1.1.3):

```text
J x^(m+1)/(m+1) · F1(m+1;p,-p;m+2;Z1,Z2).                            (L)
```

Require `c(ac+b)≠0`, `m+1∉ℤ_{≤0}`, regular `x^m,T^p` and regular
powers in `J`, and `Off` for each letter. Keep the power of the written
quotient, not a global split into separate affine powers. At `m=-1`
use S1 instead. At other negative integer `m` the lattice path takes
precedence; otherwise no resonant Appell formula is implied. At the
regular origin with literal nonnegative `m` only the lattice path
need be used. This is a normalization into a released terminal.

## Placement, measure, and intended coverage

At source or already-normalized residual, dispatch S1 first for its four
orders and S2 for the reciprocal square at `k=0`; S+ handles the other
positive lattice cases. Q requires even `m` and is disjoint from `n=2`
lattice order, and L is the remaining unaligned linear reciprocal.
Use structural selectors for exponent/lattice decisions and constant
nonvanishing tests. Use `ConditionalExpression` for the local quotient
scale in S when it is not `e^m`; also for written argument restrictions
of P (separate direct and reciprocal values in that order), S+, S2's
split and Appell child, and QA and L. In Q the center is a parameter
choice, not a test on the integration variable; its change of variable
retains all source cuts, and a residual or terminal with extra pointwise
domain tests carries them on its **result**, not on `Int`. For an ordinary
S/S1 or Q transfer that adds no condition beyond the source and a
parameter guard, use ordinary `Subst`. Don't use one chart's failure to
take a problem away from a released rule. No global gluing across a
pole, the source cut, or an artificial residual cut is claimed.

Use a lexicographic **stage** before degree or pole order: source
composed power > coordinate reduction > canonical polynomial/rational
or quadratic-product child > terminal. S can be fused directly into S1,
S2 or S+; never send their children back through the composed-power
matcher. For finite expansion, eliminate the number of unexpanded
integer factors (or remaining summands if implemented by a recurrence).
For a rational coefficient cancel common factors first; polynomial
long division lowers degree, and the partial-fraction split lowers the
number of distinct poles per child (use the proper rational stage when
there is just one). P and the log/power kernels have no residual. S2
and Q's degree-one factor expand once, not recursively. The
quadratic-product paths use the terminal library's own descending
measures: remove integer powers, then lower excess pole orders or
polynomial degree, only on the library's stated ranges. Select QA
instead of speculative recurrences or a handoff that could return to Q.

Aim for separate real and complex local coverage: for every regular
point of each inventory shape, prefer a productive released path;
otherwise show that a proposed reduction is defined and its child has a
covered continuation, or a written terminal chart is defined there.
First establish this on the union of the explicit charts above (with
P's joint coverage on its nonzero-pole domain). Include regular origin
points of Q and ordinary positive-lattice polynomial points; no value is
required where the source is itself undefined. Full parameter coverage
is an objective, not a claim of this plan. The work shapes have routes
on representative domains; still open are the real `A<0` centered
chart, uncovered exterior/complex Appell cut components, regular
points on an artificial S2 pole, real irreducible poles with symbolic
`p` in S1, S+ resonance or normalized cut, and nonconstant degeneracies
outside the available zero/proportional-factor reductions. Generic
nonlattice orders other than L and Q aren't targeted. At a genuine cut
crossing of `W` for fractional `q` there is no common analytic chart;
integer `q` is different and must not inherit that cut. At `W=0` a
nonnegative integral inner power may be regular but S+'s quotient and
some child coordinates may not be; seek polynomial/released cases
first. These limitations are domain gaps, not additional selectors.

## Reuse and next proof boundary

- `OSR/Toolkit/BasicSourceImageSubstitutions.lean`,
  `ChainRuleSubstitution.lean`, `DerivedSubstitution.lean` for `Subst`;
  `ComposedReductionSlopes.lean` (`holds_on_slopes`) for explicit
  residual derivatives. `ConstantMonomialScale.lean` already has
  `constant_monomial_scale_holds_complex`; instantiate the analogous
  real derivative separately. Use `LocallyConstantRatios.lean`
  (`logarithmic_derivative_eq_of_proportional`),
  `LocallyConstantPowers.lean`, `IntegerPowerShift.lean` and
  `NestedMonomialPrimitive.lean` for scales, integer shifts and
  monomial endpoints. `SquareRootSubstitution.lean`
  (`hasStrictDerivAt_div_root`), `ReciprocalRootSubstitution.lean`
  and the three-binomial `QuadraticConic.lean` are the closest
  root-substitution components; keep the signed coordinate.
- Use `Heads.hypergeometric2F1` and `Heads.appellF1` with the independent
  real/complex laws in `Hypergeometric2F1Calc.lean` (`comp`,
  `hasDerivAt_binomial_power_antiderivative`), `Hypergeometric2F1Range.lean`,
  `AppellF1.lean` (`appellF1_deriv`, `realAppellF1_deriv`), and
  `AppellF1Calc.lean` (`hasDerivAt_two_binomial_powers`). Reuse `Log`,
  `Abs`, `Sqrt`, and existing `EllipticF/E/Pi` terminals, not a real
  projection or a new head. `PartialFractions.lean` and
  `QuadraticPartialFractions.lean` supply algebraic split tools;
  do not assume they implement arbitrary factorization.
- Three-binomial continuation records are in `rubi-extension/1.1.2.5.m`
  and `1.1.2.6.m` in the three-binomial extension. Its
  `OSR/RubiExtension/Toolkit/{SquareNormalization,FiniteHermite,PolynomialHermite,LegendreReal,LegendreComplex}.lean`
  supply signed sheets, reduced pole and polynomial degrees, and
  existing elliptic derivatives. These records are not a blanket
  completeness theorem. Import selected toolkit lemmas only, not a
  released statement/proof unit from another section.
- After review only: propose written `.m` and ledger rows in the common
  format and use the shared typed checker for conditional results. No
  new statements, proof files, ledger rows, or executable Rubi rules
  are part of this plan.

Run `nice -n 15 python3 rubi-extension/composed-powers/check_formulas.py`
with `mpmath` installed. The optional `work.json` argument checks the
ID inventory. At 40 decimal digits the script uses centered differences
with step `10^-13`, including both coordinate directions over ℂ. The
substitution-only checks integrate the child over the short stencil
interval using Simpson quadrature. For the closed forms the selected
letter stays fixed during differentiation. The check made 981 derivative
comparisons with mpmath 1.4.1. The work IDs label representative paths;
the values exercise their charts, not every parameter specialization.
