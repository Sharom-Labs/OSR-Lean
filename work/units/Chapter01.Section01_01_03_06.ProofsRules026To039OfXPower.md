# Chapter01.Section01_01_03_06.ProofsRules026To039OfXPower: 1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r

File: `OSR/Rubi/Chapter01/Section01_01_03_06/ProofsRules026To039OfXPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.6 #32 `rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion_holds_complex_integer_exponents`, `rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansion_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p, q): fully proved only under fractional_powers/1.
- Result has 2 residual integral(s).
- Closest proved rule: 1.1.3.6 #32, `OSR.Rubi.rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsFactorPower` (similarity 1.0).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_], Add[e_, Multiply[f., Power[x_, n_]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p, q}, x]}
result:     Add[Star[e, Int[Multiply[Power[Multiply[g, x], m], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[c, Multiply[d, Power[x, n]]], q]], x]], Star[Multiply[f, Power[Multiply[g, x], m], Power[Power[x, m], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[c, Multiply[d, Power[x, n]]], q]], x]]]
```
