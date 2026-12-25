# Chapter01.Section01_01_03_03.ProofsRules001To027OfTwoBinomialPowers: 1.1.3.3 (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_03/ProofsRules001To027OfTwoBinomialPowers.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.3.3 #37 `rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_03Rule037SqrtQuarticBinomialOverQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.3 #41, `OSR.Rubi.rubi01_01_03_03Rule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule041OneOverProductOfSqrtQuarticBinomialAndQuarticBinomialExpansion` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], Power[Add[c_, Multiply[d., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], NegQ[Multiply[a, b]]}
result:     With[{Set[q, Rt[Multiply[-1, a, b], 4]]}, Add[Multiply[a, Power[Multiply[2, c, q], -1], Atan[Multiply[q, x, Add[a, Multiply[Power[q, 2], Power[x, 2]]], Power[Multiply[a, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]]]], Multiply[a, Power[Multiply[2, c, q], -1], Atanh[Multiply[q, x, Add[a, Multiply[-1, Power[q, 2], Power[x, 2]]], Power[Multiply[a, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]]]]]]
```

### 1.1.3.3 #5 `rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_03Rule005OneOverProductOfCubeRootOfCubicBinomialAndCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.4 #39, `OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules039To076OfXPowerAndQuadraticBinomialByExpansion` (similarity 0.78).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]], Add[c_, Multiply[d., Power[x_, 3]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     With[{Set[q, Rt[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[c, -1]], 3]]}, Add[Multiply[Atan[Multiply[Add[1, Multiply[2, q, x, Power[Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Sqrt[3], c, q], -1]], Multiply[Log[Add[c, Multiply[d, Power[x, 3]]]], Power[Multiply[6, c, q], -1]], Multiply[-1, Log[Add[Multiply[q, x], Multiply[-1, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, c, q], -1]]]]
```
