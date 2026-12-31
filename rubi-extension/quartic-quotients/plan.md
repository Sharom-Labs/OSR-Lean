# Quartic trinomials with polynomial weights and quotients

**Plan for approval.** This covers Rubi §§1.2.2.7–8 only. No new downvalues,
proofs, or special-function heads in this round. Nested quartic roots
(§1.4.3) are out of scope.

## Corpus and classification

The summer-2024 corpus records 167 Rubi failures in these two sections.
Hash the full input command after replacing each digit run by `#`, using
SHA-256 modulo four. Only nonzero buckets were materialized. Bucket zero
is still closed; the counts below include no holdout classification.
No stored answer was used.

| Section | Failures | Work | Held aside | Conic | Elliptic | Symbolic binomial order |
|---|---:|---:|---:|---:|---:|---:|
| §1.2.2.7 | 79 | 64 | 15 | 10 | 50 | 4 |
| §1.2.2.8 | 88 | 82 | 6 | 0 | 82 | 0 |
| Total | 167 | 146 | 21 | 10 | 132 | 4 |

Write `t=x²`, `D(t)=d+e*t`, and `T(t)=a+b*t+c*t²`. Missing `b` includes
both printed signs of the pure quartic. All work inputs have the form
`x^(2m) P(t) D(t)^q T(t)^p`, with an even polynomial weight in `x`, here
represented by the polynomial `P` of degree at most three in `t`. The
§1.2.2.8 quotient cases allow negative integer `m`, down to `−7`.

- **Conic:** `p=−2` and `q` is half-integral. IDs 39361, 39362, 39364–39366,
  39502–39504, 39506, 39507.
- **Elliptic:** `p` and `q` are both half-integral (an integer plus `1/2`),
  with `t D T` generically squarefree. This includes the high even poles at
  `x=0`; they are branch poles in the `t` chart, not extra third-kind heads.
- **Symbolic:** `p=−2` and `q` is a genuinely free parameter. IDs 39468,
  39472, 39600, 39604. Dispatch specialized integral and half-integral `q`
  to the rational and conic routes first.

### How many need an ordinary simple elliptic pole?

For the elliptic cases put `j=q+1/2`, `k=p+1/2`, and
`R(t)=t^m P(t) D(t)^j T(t)^k`. Away from degeneracies, any genuine finite
poles of `R` are at branch points. After a reciprocal chart, only old
`t=∞` can supply an ordinary simple pole. Its residue is zero when
`L=m+deg(P)+j+2*k≤0` (17 work inputs in §1.2.2.7, 34 in §1.2.2.8).
For `L≥1`, inspect the coefficient of `s^(L−1)` in

```
(s^deg(P) P(1/s)) (1+(d/e)*s)^q (1+(b/c)*s+(a/c)*s²)^p.
```

For 39460 and 39464 the potential residue cancels identically: the
linear coefficient of `P` is `C*d`, its quadratic coefficient is `2*C*e`,
and `b=0`. The other 79 have a nonzero coefficient at a rational
specialization (31 in §1.2.2.7, 48 in §1.2.2.8), so a generic rule cannot
omit the third-kind path. One witness uses `(A,B,C,D)=(2,3,5,7)` for
polynomial coefficients and `(a,b,c,d,e)=(7,11,5,3,2)`, keeping each printed
zero or minus sign. This is a residue classification, not a solve count.

## Three general paths, one rational-weight reducer

1. **Normalize the even weight and lower the degree of the radical.** Pull
   back with the signed sheet `y=x*Sqrt[D(t)]*Sqrt[T(t)]`, without replacing
   it by the principal square root of a product. For the two half-integral
   powers, `y²=t*D(t)*T(t)` and the differential is `R(t) dt/(2y)`.
   This quotient of the even sextic is elliptic, not a general genus-two
   input. For the single half-integral power omit `Sqrt[T]` from the sheet;
   then `y²=t*D(t)`, with rational weight `t^m P(t) D(t)^j/T(t)^2`.
   Rationalize this conic with the existing Euler/signed-square chart and
   integrate its rational part by partial fractions. When a coefficient
   vanishes, `T` has a repeated root, or `t,D,T` share a factor, extract
   the actual square first and dispatch to the lower-degree chart. Do not
   divide by a discriminant, a slope, or a root separation before testing
   it. Integral powers of both source factors instead go to rational
   integration directly.
2. **Reduce the elliptic rational differential once, then close the
   residual.** For `e≠0` take `u=1/D(t)` and `Y=u²*y`. The cubic is
   `(1-d*u)*(a*e²*u²+b*e*u*(1-d*u)+c*(1-d*u)²)/e³`, and
   `dt/y=−du/(e*Y)`. Thus the only possible nonbranch denominator in the
   transformed rational weight is `u` (old infinity). The shared Hermite
   correction differentiates `S*Y` to `(F*S'+F'*S/2)/Y`, where `F=Y²`.
   Remove branch poles and higher nonbranch orders, and lower polynomial
   degree. Integrate the surviving `h0+h1*u+h2/u` over `Y` by the existing
   first-, second- and third-kind terminals. Omit the third kind when its
   residue is zero; omit zero moments rather than emitting a generic sum.
   Use exact rational division and partial fractions, not coefficient
   matching on a sample point. The degree drop or pole excess decreases at
   each phase; the reduced terminal must not call the original matcher.
3. **Split the rational factor for a free `q`.** Partial-fraction `P/T²`
   in `t` into a polynomial and powers of one linear factor at a time.
   With a nonzero root `r`, each normalized term is a constant times
   `t^i D(t)^q (1-t/r)^(-h)` in the original `dx` measure. Its centered
   primitive is a constant and any locally constant phase times
   `x*t^i/(2*i+1)` times
   `AppellF1[α,-q,h,α+1,-e*t/d,t/r]`, with `α=i+1/2`. Polynomial terms use
   `h=0` and no second cut. A pole at `r=0` changes the integral monomial
   order instead of introducing `t/r`. Here `i` is integral, so `α`
   cannot hit a nonpositive integer. Preserve the written cut conditions on
   each active Appell factor; a matcher unable to decide a guard does not
   establish it. This yields a two-variable terminal, not a new
   Lauricella head or an Appell call with both roots still in its argument list.

## Real and complex proof targets and remaining gaps

**Real.** Keep the actual half-power domain (`D,T>0` for active real
radicals on the regular charts), and permit negative `x`. For the conic,
choose a real Euler chart through a regular real point; real rational
quadratic poles give logs or arctangents on their proper domains. For
split elliptic curves select a signed real Legendre chart. If `T` has a
conjugate pair, the reciprocal cubic has one real root and a conjugate
pair; use the existing real cubic terminal, including its real simple-pole
cases, rather than a sum of complex heads presented as real. At a regular
original `x=0`, use the undivided signed identity and a removable
correction, not a theorem with an `x≠0` assumption. If the source itself
has a pole there, exclude it. A nonconstant symbolic real power is
restricted to its real domain; on the centered real Appell chart require
`d>0` and real roots in the partial fractions, with each active factor
on its defined side. Dormant factors add no cuts.

**Complex.** Use the source principal-power domains and the actual local
Legendre/Appell conditions independently. Preserve the sheet whose
product defines `y` and carry any constant phase; a complex factorization
alone does not identify principal roots. Over a squarefree field chart,
split the cubic and use the complex Legendre terminals on a valid local
Möbius chart. The conic also has rational charts over ℂ, with local logs
for ordinary poles. For the four symbolic cases, complex factorization
lets each partial fraction use the centered Appell path where its active
arguments lie in the existing head domain. Branch changes need a separate
proved chart; do not continue through a cut implicitly. Write the choices
using sign tests or arguments of nonzero quantities, without component
selectors.

**No proposed result in the existing real heads on some slices.** The four
symbolic IDs 39468, 39472, 39600 and 39604 have an open real slice when `T`
is irreducible and `q` stays general (for example `T=1+t²`, `D=1+t`). The
real Appell interpretation takes real arguments; a conjugate pair of
complex Appell values is not a real terminal in the current language.
An exterior real interval with `D>0` but `d≤0`, or an interval beyond the
centered Appell cuts, is likewise not covered by the centered rule. A new
chart would have to be justified separately. This is a limitation of the
known routes, not a non-expressibility theorem. No fixed half-integral
work input has been identified as needing a new head; that does not assert
all real or complex parameter components are already covered by proofs.

## Reuse and first implementation milestone

- **Three-binomial extension:** `OSR/RubiExtension/Toolkit/FiniteHermite.lean`,
  `PolynomialHermite.lean`, and `CubicHermiteReduction.lean` already handle
  repeated branch and ordinary poles, polynomial reduction and uniform
  rational weights. `RealSplitQuarticIntegral.lean` and
  `ComplexSplitQuarticIntegral.lean` compose the split terminal with those
  corrections. Reuse their local Legendre and finite-pole ingredients;
  prove the weighted source pullback instead of redoing reduction.
- **Trinomial extension:** `CubicNormalization.lean` and `CubicChart.lean`
  in §1.2.2.4 give the reciprocal signed normalization and the real
  conjugate-pair terminal, with the signed original center.
  `rubi-extension/trinomials/HermiteHandoff.lean` composes the same
  denominator factors with the shared reducer. Its numerator construction
  is monomial; extend composition to finite polynomial weights by linearity.
  The conic handoff and existing rational/partial-fraction toolkit handle
  the lower-degree pieces. §1.2.2.3 `SymbolicBinomialOrder.lean` already
  differentiates one repeated-linear-pole Appell term in each domain;
  `SharedFactorTerminal.lean` handles two symbolic factors. Reuse the
  existing `AppellF1` derivative and the established registered head, not
  a new representation of a conjugate pair.
- Keep genuine released closures first. §1.2.2.7 #13–16 are special
  elliptic terminals; #43–44 and #54–55 are direct forms. Most remaining
  rules there and all §1.2.2.8 forms emit residual integrals. Retain useful
  released reductions and degenerate closures, but do not loop on
  expansion that leaves the same rational weight. Before changing
  placement, check overlapping previously solved input IDs, not just counts.
- After approval, first prove the weighted signed handoff and replay three
  work witnesses: 39361 (conic), 39596 (elliptic with possible nonzero
  ordinary residue), and 39604 (symbolic Appell on both domains where the
  stated conditions hold). Add 39460 as the zero-residue regression and
  39725 as a high branch-pole check. Exercise negative `x`, a regular
  original center, split and conjugate real cases, complex cuts from either
  side, repeated roots, and nonresonant symbolic parameters. Compare
  derivatives against the written inputs. Then replay all 146 work cases,
  freeze the rules and probes, and open the 21 held-aside inputs once.
