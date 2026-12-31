# Weighted even trinomials — plan for review

Base `aa5d407f1`. This is a plan and a numerical check, not a proof or an implementation of a Rubi rule. IDs refer to Nasser M. Abbasi’s [12000.org collection](https://12000.org/); the inventory uses the integrands, not the stored primitives. Release rule numbers below are from the 4.17.3.0 rows of `data/rubi-release-rules.tsv`. The stop traces describe rules and their residual shapes.

## Part I — §1.2.2.4 (159 work integrands)

Write `t=x²`, `D(t)=d+et`, `T(t)=a+bt+ct²`, `Δ=b²−4ac`. In the binomial rows below, `c` in these formulas is the *signed* coefficient (in particular use `−c` for the printed `a−cx⁴`). Counts are shape counts, not assumptions on the signs of symbolic parameters. In the table, J is the factor handoff, E the single-conic route, H the cubic differential route, and R the rational dispatch described below.

| Shape | Count | Work IDs | Route |
|---|---:|---|---|
| `b=0`, `p=−2`, `q=−1/2,−3/2`, even integer `m` | 15 | 38130–38144 | E; J also applies on the split locus |
| `b=0` (printed minus), `p,q∈½+ℤ`, even integer `m` | 94 | 38349–38363, 38370–38371, 38373–38396, 38398–38406, 38412–38424, 38431–38441, 38445–38447, 38449–38465 | J, otherwise H over ℝ |
| `p=−2`, odd integral Laurent weight (`A/x³+B/x`) | 1 | 38659 | R |
| `p=−2`, symbolic `m`, `q=1,−1,−2` | 3 | 38703, 38705–38706 | J where split; R on integer `m`, receiver B5 on rational `m` and valid single-pole charts; real unsplit nonrational case open |
| General `T`, `p=−2`, `q=−1/2,−3/2`, even integer `m` | 12 | 38782–38787, 38790–38795 | E; J also applies on the split locus |
| General `T`, `p,q∈½+ℤ`, even integer `m` | 33 | 38957–38965, 38971–38978, 38980–38982, 38988–38996, 39000–39003 | J, otherwise H over ℝ |
| `p=−2`, symbolic `m,q` | 1 | 39029 | J where split; E or R on their restrictions, A on centered charts; general unsplit real terminal open |

### What already happens in Rubi

- #3–6 extract a monomial only when the binomial has no constant; #7–10 substitute `x²` at odd integer `m` and leave `t^((m−1)/2)D(t)^qT(t)^p` (including the `m=1` shortcut). This is elementary rational integration for 38659 after distributing the two terms. It refuses all 154 even-order radical rows. #23–24 clear a fractional leading order when `p` is integral, not a free symbolic order; they do not remove the quartic denominator.
- On the 27 conic rows, #41–44 can expand the rational product with integral `q` but refuse the half orders. #45–60 mainly treat a *first* quartic denominator, not its square; e.g. #57–58 use integer `m` to call `ExpandIntegrand[D^q (fx)^m/T]`; #59–60 split this into integrals `D^q (fx)^m/(x²−r±)`. The apparent square-denominator route #29–32 raises the quartic order but its numerator is `D` to the **first** power, so it refuses these `q`. #17–22 require positive integral `p`. #103–104 require integer `q>1`; #105–106 do not force expansion for these negative half orders. E replaces the residual chain by one rational integration, including at coincidences of rational poles after substitution.
- On the 127 double-radical rows, #25–36 shift the quartic order or weight only with the *first* power `D`; #61–100 (including the large/small even-order shifts #97–100) specialize `q=−1`. They do not handle a surviving half order in `D`. #101–102 apply only at the middle kernel `x^(2j)/(√D√T)`: they produce `x^(2j−3)/(√(e+d/x²)√(c+b/x²+a/x⁴))` times a locally constant quotient, **without** substituting into or evaluating a cubic elliptic integral. That kernel is a target for reduction, not a claim that the other released selectors get all the work inputs to it. #107 requires negative integral `q`; #108–109 mark unintegrable.
- For 38703/38705/38706/39029, `IntegerQ[m]`, `FractionQ[m]`, or a strict inequality on an exponent cannot be inferred from a bare symbol. #105 can request expansion (e.g. `q=1`), but that still requires solving weighted `x^m` rational-denominator terms. In particular neither expanding `D` nor factoring `T` alone establishes a terminal for arbitrary complex orders. Leave established successful chains ahead of these fallbacks, including rational `ExpandIntegrand`/partial fractions, odd-order substitution, the releasing sign charts and special coefficient matches.

### J — factor once, hand off once

For `c≠0` put `r±=(−b±√Δ)/(2c)`, `L±=t−r±`. The three-binomial target in `x` is `(fx)^m D^q L+^p L−^p` times a constant. For integral `p`, the constant is `c^p` and no sign adjustment is required. For nonintegral `p`:

- **ℝ:** real root factoring exists exactly when `Δ≥0`. On `T>0` and `L±≠0`, take each `U±=sgn(L±(t₀)) L±` at the chart center; then `T^p=|c|^p U+^p U−^p`. This includes `c<0` and opposite signs of the unadjusted factors. At an integral positive order use the polynomial identity at a zero; do not extend a fractional rule through a source cut merely by cancellation. At `Δ=0` there is just a repeated base; combine the two orders on the same signed chart. When `a=0` one factor is `x²` and can be merged with the weight using signed powers, not an unrestricted power-of-a-power rewrite. If `c=0`, use the existing two-binomial/monomial dispatch. For `b=0` the real split condition is precisely `ac≤0` (for printed `a−cx⁴`, `ac≥0` in the printed variables). **No** real three-binomial handoff with real coefficients for `Δ<0`. A real positive half-power source in the latter case has `c>0`; an integral power has no such restriction.
- **ℂ:** every quadratic splits. For nonintegral `p`, on a connected principal chart with `T,L±` in the slit plane, carry the multiplier `T(t₀)^p/(L+(t₀)^p L−(t₀)^p)` from a single sample in the chart. To cover preimages of an auxiliary cut, rotate `L±` by constant unit phases chosen at `t₀`, and use those same bases in the multiplier. Only the original principal cuts remain compulsory. A nonzero constant `c` or a discriminant on the cut is not a moving power; choose a square root of `Δ` as a coefficient, not a differentiable expression in `x`. Keep `D^q` and `(fx)^m` as written (including their own domains). Coincident/proportional factors are combined by the receiver or before calling it; retain the original source domain.

Thus all 127 double-radical IDs have a complex handoff and a conditional real one, not 127 unconditional real factorizations. The 27 conic and 4 symbolic IDs likewise admit J wherever it splits; prefer R/E where they already yield a terminal without dependence on the receiver. 38659 is rational without J. Target [`rubi-extension/three-binomials/plan.md`](../three-binomials/plan.md), §1.1.2.5/6: pass the signed/phased bases, all four exponents, and the retained source domain. Its B1–B4 cover the fixed-order handoffs (in particular `h=3` for the 127 double radicals, `h=1` for the 27 conic rows); use its B3 split-real and complex charts, including the proposed complex re-centering fallback. Share its B2 Hermite kernel and B4 rational/conic terminal; H1 below only needs the irreducible-quadratic version of B2 and H2 is the new real chart. Its B5 covers the symbolic `m` cases with integral `q`, on its rational-weight or single-pole charts. Independent symbolic `q` is not covered by that guarantee. These are interfaces to planned rules, not assertions they have been implemented.

### E/R — one conic or no conic

For integral `m,p` and half-odd-integral `q`, set `y=√D(x²)`, `N=q+1/2∈ℤ`. With `x₀` a regular point and `y₀=y(x₀)`, use the line coordinate `z=(y−y₀)/(x−x₀)` extended at `x₀` by `ex₀/y₀`. Its inverse and rational residual are

```
X(z)=x₀+(2ex₀−2y₀z)/(z²−e),   Y(z)=y₀+z(X(z)−x₀),
∫ (fX)^m (d+eX²)^N T(X²)^p X′(z)/Y(z) dz.
```

Exact regular chart: `de≠0`, `y₀≠0`, `D>0` over ℝ or `D` in the principal slit over ℂ, rational terms defined, and `z²≠e`; at the center `z²−e=−ed/y₀²`, so this covers each such center, including `x=0` if regular. Evaluate `z` near the center by `(e(x+x₀))/(y+y₀)` to avoid the artificial `0/0`. For `e=0` extract the defined constant; for `d=0,e≠0` take the local linear sheet `y=κx`, `κ=y(x₀)/x₀` (real positive radical requires `e>0`, on either half-axis). This leaves R. Pure rational inputs with integral orders go directly to R; 38659 can first use `t=x²` (residual `(A/t²+B/t)/(2T(t)²)`) on `x≠0`. If `f=0` or either polynomial is identically constant, decide the original power first: defined constant or zero is admitted, undefined negative power is not.

R is ordinary rational integration after exact polynomial division and factorization; over ℝ use real linear factors and positive monic irreducible quadratics `Q=(z−h)²+k²`, `k>0`. A simple linear pole uses `log|z−r|`; over ℂ use `Log((z−r)/(z₀−r))` on the slit (and a complex factorization); at a repeated linear pole `j>1` use `(z−r)^(1−j)/(1−j)`. For `Q^(−j)`, `I₁=atan((z−h)/k)/k`, and for `j>1`, `I_j=(z−h)/(2k²(j−1)Q^(j−1))+(2j−3)I_(j−1)/(2k²(j−1))`; a `Q′` numerator integrates by a log (`j=1`) or a power (`j>1`). Do not require the quartic to have simple roots for this route. In a lower-genus residual `W²=P` the same line construction works for `P=A u²+B u+C` through `(u₀,W₀)`: `u=u₀+(P′(u₀)−2W₀z)/(z²−A)`; use `z=W′(u₀)` at the center. Its center divisor is the quadratic discriminant divided by `4P(u₀)`; it works also at degree one. Degree zero or a perfect square uses a constant or a signed/phased polynomial sheet instead.

### H — the unsplit real double radical

Use this only after J/E/R selection. `m=2j`, `Q=q+1/2`, `B=p+1/2` are integers; the source has both radicands positive. Define `G(t)=tD(t)T(t)`. If `de≠0`, take `τ=−d/e`, `u=1/(t−τ)`, `P(u)=u⁴G(τ+1/u)`, `W=u² x√D√T`, and write the differential as `R(u) du/W` with

```
R(u)=−f^(2j) t^j D(t)^Q T(t)^B/2,   t=τ+1/u.
```

For `e=0` use `u=t`, `P=G`, `W=x√D√T` and the positive sign in `R`. For `d=0,e≠0` use `u=t` as well and remove the square `t²` from `G`. More generally, extract the maximal square `S²` from `P`, use the sheet `W/S`, and replace `R` by `R/S`. Degree ≤2 is E/R with the general conic line or a constant sheet. Zero/constant radicands are decided before this normalization. These identities hold over ℂ on the original principal charts as well; use the written product for `W`, not `√P` chosen independently. In the regular unsplit real case (`Δ<0`, both radicands nonconstant except possibly `D`, `d≠0`), the reduced `P` is cubic with one real simple root `r` and a nonreal pair `α±iβ`, `β>0`. The possible finite poles of `R` are branch factors of `P`, plus `u=0` in the reciprocal chart, which represents `t=∞` (unbranched for the quartic `G`).

**H1: rational reduction of the differential.** Subtract a derivative of `WA` by subtracting `P A′+P′A/2` from `R`. At a monic irreducible factor `g`, for a residual leading coefficient `N/g^k`, choose the numerator `M` by the following congruences modulo `g`:

| Pole | Term to add to `A` | Congruence for `M` |
|---|---|---|
| `g∣P`, `k≥1` | `M/g^k` | `(1/2−k)(P/g)g′ M = N` |
| `g∤P`, `k>1` | `M/g^(k−1)` | `−(k−1)P g′ M = N` |

Use `deg M<deg g`. Work over ℝ with a quadratic `g` intact, or over ℂ with linear factors. In characteristic zero the indicated multipliers are units exactly on the respective squarefree/relatively-prime charts. After the finite poles, cancel a polynomial leading term `h u^n`, `n≥2`, with `A=h u^(n−2)/(lc(P)(n−1/2))`. The output is `WA + ∫(h₀+h₁u+h₂/u) du/W`, omitting the simple pole when absent. This avoids recurrences dividing by the total original order at resonance. A simple branch pole is eliminated; a simple nonbranch pole is not. For a cubic *without* a nonbranch pole the terminal needs only F/E.

**H2: terminal real Legendre chart.** Put `σ=sgn(lc(P))`, `h=√((r−α)²+β²)`, `v=σ(u−r)/h`, `a₀=σ(r−α)/h`, `k=(1−a₀)/2`. At regular nonzero `x`, `v>0`. Use `w=sgn(x)√v`, `φ=2 atan w`, `z=cos φ`, `S₁=sin φ`, `K=√(1−kS₁²)`, `U=S₁/K`, `c₀=σh/√(|lc(P)|h³)`. The transformed kernel is `du/W=c₀ dφ/K`. This signed amplitude also covers a regular `x=0`: in either chart `r=u(0)`, and `w=x√(v/x²)` uses the regular positive extension of the quotient (`v/x²=σ/h` for `u=t`; for reciprocal `u`, `v/x²=σ/[hτ(t−τ)]`). Use the latter simplified quotient, not division by `x²`. At such a center `j≥0`, all terms of `A` are regular there, and no nonbranch pole is at `r`.

Write `F=F(φ|k)`, `E=E(φ|k)`. Primitives, with the common factor `c₀` left outside, for `1,v,1/(v−s)` against `dφ/K` are `F`, `V=2 S₁ K/(1+z)+F−2E`, and `J_s` below. Combine as

```
WA + c₀[(h₀+r h₁)F+σ h h₁ V + h₂ J_s/(σ h)],   s=−r/(σ h).
```

The last term is absent when `h₂=0`; otherwise `s≠0`. Let `L_λ(U)` be the primitive of `1/(1+λU²)`: `U` for `λ=0`, `atan(√λ U)/√λ` for `λ>0`, and `log|(1+√(−λ)U)/(1−√(−λ)U)|/(2√(−λ))` for `λ<0`, where the denominator is not zero.

- `s=−1`: `J_s=(F+L_k(U))/2`.
- `s=1`: `J_s=−(F+L_(k−1)(U))/2`.
- Otherwise set `b₀=1+s`, `d₀=−4s`, `n=−b₀²/d₀`, `a₁=1−s`. For `s<0` use
  `J_s=−F/b₀+2[a₁ Π(n;φ|k)+b₀ L_(k−n)(U)]/(b₀ d₀)`.
- For `s>0`, `s≠1`, set `L=√(n−k)U`, `l=a₁/b₀`, and `R=1−(k/n)S₁²`. Use
  `J_s=−F/b₀+2{a₁[F−Π(k/n;φ|k)] + b₀ log[(R(1+L)²+(z+l L)²)/((z−l L)²+R(1−L)²)]/(2√(n−k))}/(b₀ d₀)`.
  Neither sum of squares vanishes off the true pole `z=l` because `R>0`. The
  ratio is regular at the reflected point, and at zero it equals 1. It
  exchanges numerator and denominator when the amplitude changes sign.
  See [the real terminal and its witnesses](cubic-terminal.md).

The real terminal conditions are `β>0`, `0≤v<∞` (zero only with the regular signed amplitude), `0<k<1`, and `v≠s` when the pole is present. All Pi calls here have characteristic `<1`; thus their whole real segments are valid. On complex inputs use J, not a new global complex Legendre convention. H1 and the coordinate identities are field-generic; their numerical complex checks and the local analytic continuations of H2 use the same square-root sheet and logs (for negative signed charts continue the odd chart). If H2 is reused as a complex local chart later, require the square-root/atan/log and OSR F/E/Pi principal domains of the actual expressions, with any constant phase correction carried explicitly. Do not export real sign or absolute-value selectors as complex rules.

### Order, coverage, and reuse

No released solver is replaced. Run these as fallbacks before #108–109 (and before a no-progress `ExpandIntegrand` retry), after genuine released closures. Do not restart the same matcher on a normalized residual. Use a lexicographic phase tag: unnormalized input → split handoff **or** rational/conic/cubic chart → Hermite finite-pole excess → polynomial degree excess `max(deg−1,0)` → terminal atoms. For H1 the excess is the sum of all branch pole orders plus `max(k−1,0)` at other finite poles. A correction introduces no new finite poles and reduces its selected order, even if a polynomial part grows. Rational division and partial fractions are finite, with proper denominator degree as split measure and pole order as terminal measure. J lowers the number of unsplit quartics (the receiver cannot refactor a handed-off expression back into this family). Degree loss via square extraction precedes the conic phase. The tables list ownership, not an assumption that an existing residual evaluator already terminates.

**Coverage target for this stage:** for integer `m,p,q`; or integer `m,p` and `q∈½+ℤ`; or even integer `m` and `p,q∈½+ℤ`, produce a terminating primitive chain on neighborhoods of all regular source points over ℝ and ℂ, conditional on the corresponding three-binomial terminal on split charts. Use E/R for integer quartic orders and H for unsplit real double radicals. Include coincident/vanishing coefficients, the signed center and canceled source exclusions. Real zeros at which a written noninteger power has a value on a neighborhood (e.g. positive order at a double zero) need separate glue or multiplicity normalization, not a density argument; the off-cut theorem comes first. 38659 and the 154 fixed-order radical rows are within this scope. The four symbolic-order inputs have covered restrictions and a handoff but are **not** claimed closed on all parameters: weighted rational factors at nonrational `m` with irreducible real quadratic in `t`, and the remaining off-chart independent `m,q` cases, need a wider receiving terminal and treatment of resonances. A below uses an existing two-factor head on the centered chart. General non-half-integral powers on non-split charts can have higher-genus or nonalgebraic differentials and are not covered by H. Coverage for all fixed shape parameters is the broader objective, not a theorem this first extension would already deliver.

**OSR reuse:** `OSR/Toolkit/QuarticRootFactors.lean` (`quartic_unit_factors`, `hasDerivAt_root_product_div_root_eq_zero`), `LocallyConstantPowers.lean` (`InterpretationLaws.hasDerivAt_pow_div_pow_mul_pow_eq_zero`), `HalfPowerDerivatives.lean`, `RealPowerValues.lean`, `ComplexSquareRoots.lean`, `SignedSquareSubstitution.lean`, `ChainRuleSubstitution.lean`, `EulerSubstitutions.lean` (`hasStrictDerivAt_root_quadratic` and the Euler rational parametrizations), `PartialFractions.lean` (`inverse_powers_eq_partial_fractions`), and `QuadraticPartialFractions.lean`. Use existing `EllipticF`, `EllipticE`, `EllipticPi` heads and their amplitude derivatives (`hasDerivAt_realEllipticF`, `hasDerivAt_realEllipticE`, `hasDerivAt_realEllipticPi`); the real Pi change of characteristic already has the log derivative ingredient. `EllipticPiQuartic.lean` (`sin_two_arctan`, `hasDerivAt_ellipticPi_quartic_complex`) and `EllipticFoldedWeightedQuartic.lean` are nearby chart patterns, not imports of other sections’ proof units. The new ingredients beyond the shared reducer are a modular Hermite step at an irreducible quadratic and the real one-conjugate-pair terminal. Add new helper files only. Record rule placement and regressions in the extension ledger, keep Rubi and Lean forms checked by the translator, and use provisional extension provenance, not original Rubi numbers. Regression gate after review: preserve baseline dispatch and closure for the 1,312 `already-solved.json` cases (881 §1.2.2.4, 401 §1.2.2.3_a, 30 §1.2.2.3_b), including sign-specific one-quartic terminals and cases where expansion already succeeds. Compare by ID, not just count. If a released chain aborts before reaching a fallback, design a bounded preflight only for that chain, after checking the overlapping solved cases. Run holdouts only after the rules are frozen. These are implementation gates, not claims of an executed Rubi regression.

## Part II — §1.2.2.3 (54 work integrands)

These are the zero-weight slice (`m=0`), all `b=0` after giving the coefficients of `D,T` distinct names. The 36 elliptic shapes break into 24 generic double radicals and 12 single radicals with a shared factor; they do not require a second double-radical reduction.

| Shape | Count | Work IDs | Route |
|---|---:|---|---|
| `D=d±et`, `T=±(d²−e²t²)`, `q=1`, `p=1/2,3/2,−3/2,−5/2,−7/2,−9/2` (including the normalized `d=1` rows) | 12 | 37450, 37476, 37485, 37526, 37535, 37554, 37561, 37708, 37716–37719 | C0 below: collapse, not a three-distinct-binomial problem |
| `p=−2,−3`, `q∈½+ℤ` (positive and negative) | 16 | 37789–37793, 37797–37802, 37834–37836, 37843–37844 | E/R; optionally J on the split locus |
| `p,q∈½+ℤ`, independent `D,T` (including normalized `T=1−t²`) | 24 | 37876–37877, 37883–37884, 37886–37893, 37895–37897, 37901–37904, 37909–37913 | J over ℂ and over ℝ when signed `ac≤0`; otherwise H, with `j=0` |
| `p=−2,−3`, symbolic `q` | 2 | 37918–37919 | J where split; R/E for integer/half orders; A below on centered charts |

**Released rules and stops.** Keep §1.2.2.3 closures ahead of the extensions; add the §1.2.2.3 fallbacks ahead of #113–114 and use the same reducer as in Part I.

- For the 12 shared-factor rows, the actual coincidence divisor `cd²+ae²` is zero, so #29 (lower positive half-order), #31 (raise negative half-order) and #54 (expand the numerator-weighted power) refuse. The related #33/#42 and #37–38 already address `D/√T` on their sign charts: the interior splits to `1/√T,x²/√T`, and the exterior has written F/E forms. The work rows are at other half orders. Do not bypass those existing bases on inputs they solve. Rules looking for `cd²−ae²=0` are testing a *different* coefficient relation with signed `c`.
- For the 16 conic rows, #6/#8/#10/#12 require positive integral `p`, #23/#25/#27 are for a *first* inverse quartic, #61 requires positive integral `q>1`, and #111 for integral `p,q` or positive integral `p` rejects the work orders. #112 requires nonintegral `p`. Thus integer partial fractions and the standalone conic integrals do not by themselves bridge the higher inverse quartic times a half-order. E rationalizes once for both exponents, no resultant divisor.
- For the 24 double radicals, #98 can lift `q<−1` in `T^(1/2)D^q` leaving a polynomial weight times `D^(q+1)/√T`; #100/#112 expand negative integral or selected orders, not a general reduction of two half orders. The kernel of the applicable neighboring #105/#109 charts is respectively `1/[x³√(e+d/x²)√(c+a/x⁴)]` or `x√(c+a/x⁴)/√(e+d/x²)`, with a locally constant multiplier. Both still need the reciprocal coordinate and an elliptic/rational terminal. Several written special-case terminals select `q=−1` or `q=1` instead (e.g. #85 is Pi for `1/(D√T)`). J and H cover different real loci rather than treating the absence of a sign selector as a global identity.
- For 37918–37919 the symbolic order supplies none of the above integer/inequality tests. The same weighted rational-factor issue as in Part I remains; reducing `T^p` to partial fractions does not by itself integrate `D^q/(t−r)^k`.

### C0 — coincident binomial and quartic, with a single-radical terminal

When `D=d+et` divides `T`, write `T=D L`; the two base handoff is `D^(p+1)L^p` with exactly the signed/rotated coefficient of J and the additional factor from writing `D` as a signed/rotated base. Equivalently take the multiplier `(D T^p)(t₀)/(U(t₀)^(p+1)V(t₀)^p)` for the chosen signed/phased `U,V` proportional to `D,L`. For the 12 IDs this division is exact, over ℝ or ℂ; when `de≠0` and `T=±(d²−e²t²)`, the two real roots are distinct. For `d=0` or `e=0`, dispatch square/constant sheets or monomials before calling a cubic. Prefer the existing two-quadratic-binomial rules (§1.1.2.3; radical pair with an integral shift), not the three-base solver. There is no requirement that the real polynomial numerator `D` be positive; on a chart with `T>0` it can be negative, which the multiplier retains. If allowing other inputs with `D` a divisor, check `e≠0`, `T(−d/e)=0`, and use exact division, not a numerical approximation.

If a released single-radical terminal refuses, use the receiver’s B1–B4 with a constant third binomial. A degree-three fallback may equivalently take `t=x²`, `P=tT(t)`, `W=x√T`, `R=D(t)T(t)^(p+1/2)/2`; H1/B2 leaves only a constant and a linear coefficient since the poles are all branch poles. The two distinct real quadratic roots and `t=0` give the existing split cubic F/E charts of B3, not a new chart or Π rule here. B1’s signed center covers a regular `x=0`; respect its original-source continuity condition. Reuse `EllipticBoundedQuartic.lean`, `EllipticExteriorQuartic.lean`, and `EllipticQuarticCharts.lean` as proof patterns for the existing sign charts.

### A — a limited Appell terminal for both symbolic-order slices

Use only after the existing and receiving terminal rules. For `p<0` integral, partial-fraction the rational `T(t)^p` into linear inverse powers `(1−t/r)^(-k)` and, if present, monomials (absorb a factor `t^s` into the weight). If a factor is repeated, keep its full order. For the `m`-symbolic but integer `q` rows, partial-fraction `D^qT^p` and use B5, including its reciprocal chart; A need not redo B5. This is a finite decomposition, not expansion of a symbolic power. Over ℝ the stated rule uses real roots only; do not claim that a pair of complex Appell values is a real expression in the existing head language.

For one term `t^s(fx)^m D^q(1−t/r)^(-k)`, put `α=(m+2s+1)/2` and `Z=1+et/d`. Write `D^q=K₀ Z^q`, using `K₀=d^q` for integral `q` and `K₀=D(t₀)^q/Z(t₀)^q` otherwise. The term’s primitive is

```
K₀ x^(2s) (fx)^m x/(2α) · AppellF1(α; −q,k; α+1; −et/d,t/r).
```

Here `d≠0` and `r≠0` when the corresponding argument is used, and `α∉{0,−1,−2,…}`. For a monomial take `k=0`, second argument zero. Real head condition `Z>0` unless `q` is a nonnegative integer, and `1−t/r>0` for `k>0`; over ℂ replace `>0` by membership in the principal slit. In addition the source powers must be defined with their local differentiation laws: nonintegral `m` requires `fx>0` over ℝ or `fx` in the complex slit, and likewise for the nonintegral `q` base `D`. Integer powers have polynomial/reciprocal domains, and powers of `x` here have integral order. At a regular center `x=0` with nonnegative combined integer order use the regular leading monomial, not logarithmic differentiation at zero. For an extracted constant `D`, or integral `q` already split as part of `D^qT^p`, use the dummy first argument zero and do not test a nonexistent cut. These are exact conditions of the chosen centered Appell chart, not necessary conditions for integrability. Do not invent head values on the cuts or at an excluded third parameter. α-resonances, real unsplit symbolic orders, and continuation to exterior or non-centered charts remain open unless an existing solver or J supplies a route. Since 37918–37919 have `m=0`, their generic centered chart is nonresonant. This is a partial closure for the six symbolic rows across both sections.

Reuse `OSR/Heads/AppellF1.lean` and `OSR/Toolkit/AppellF1.lean` (`appellF1_deriv`, `realAppellF1_deriv`, `appellF1_second_exponent_zero`), not a new Lauricella head. A reduces to one head per partial-fraction term, ordered by number of unresolved rational factors and the proper denominator degree before head evaluation. C0 strictly drops the number of distinct factors; the single-radical fallback enters H1 at cubic degree with no nonbranch pole. Neither new dispatch returns to the original family. The Part II coverage target is the Part I fixed-order theorem specialized to `m=0`, plus the 12 shared-factor half orders via C0, with the centered Appell theorem stated separately rather than silently treating its chart as whole-family coverage.

### Numerical and inventory checks

The companion `check_formulas.py` uses only `mpmath`; run it with `nice -n 15 python3 rubi-extension/trinomials/check_formulas.py` from the repository root. It differentiates the proposed primitives at several real and complex points (55 decimal digits, fourth-order centered differences), including phase extraction, conic and rational primitives, Hermite pole corrections, the complete real cubic terminal and its local complex continuations, the reflected-pole point, the signed origin, shared factors, and Appell samples. The reviewed run passed 633 derivative checks in 35 seconds. Its end-to-end cubic checks compare with the written quartic integrand rather than a stored primitive. The ID tables were checked against the two sections of `work.json`: all 159 and 54 IDs occur exactly once in their respective tables. A formula check is not a proof of branch coverage or a Rubi corpus run. No Lean statements or proofs in this plan.


### Verification status

The [release placement audit](release-order.md) identifies the constructive
routes that retain priority. The formula checks establish derivatives, not
rule precedence. They do not
establish per-problem preservation of released successes or coverage of the
kept-aside inputs.

The current Python derivative suite has passed 696 checks. The rule-source
translator and Lean also agree for the unweighted finite and infinity
conic rules, with 72 checked declarations for §1.2.2.3 and 138 for §1.2.2.4.
The written unweighted single-conic rule is separate from the weighted
pattern; its regular domain includes the source center when the radicands
and residual are defined there.

The signed real chart is written and checked for the simple-pole quotient
in 37893 on the unsplit real locus. It sends the quotient directly to the
four written pole terminals, avoids dividing by the source variable, and
handles the regular center. The general signed pullback still needs the
shared reduction handoff. The Python suite passes 714 derivative checks,
including the two signs of the simple pole on both sides of and at the center.

The unweighted zero-intercept normalization is written and proved separately
for real and principal complex powers, with coverage at every locally defined
source point of its half-order pattern. At the zero-intercept instance of
37893, the quadratic conic chart reduces the residual to a simple rational
pole. The numerical suite now passes 729 derivative checks, including the
real and principal complex zero-intercept sheets.

`RepeatedQuarticCenter.lean` handles the local real gluing step when
`T(x²)=c*B(x)^2`, `c>0`, and the quartic order is a positive half
integer. If `F` integrates the residual with the odd power of `B`,
center it at `F(r)` before changing its sign across `B(r)=0`. The
result has derivative zero at the root and recovers the original
absolute odd power elsewhere in the chart. For `B=x²-1`, a primitive
of `B` is `F=x³/3-x` and `F(1)=-2/3`; omitting the centering would
make the two branches discontinuous. `glued_at_real_root` gives the same identity in the original
coefficients when `b²=4ac`, on the half-line containing the chosen
root. The example checks the whole positive half-line, including `x=1`. This is a local pullback proof,
not a new written selector or a new head.
