# Chapter01.Section01_01_03_04.ProofsRules041To048ByExpansion: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsRules041To048ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

5 open rules, easiest first.
### 1.1.3.4 #52 `rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.4 #39, `OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules039To076OfXPowerAndQuadraticBinomialByExpansion` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[2, Power[3, -1]]], Add[c_, Multiply[d., Power[x_, 3]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     With[{Set[q, Rt[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[c, -1]], 3]]}, Add[Multiply[-1, Atan[Multiply[Add[1, Multiply[2, q, x, Power[Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Sqrt[3], c, Power[q, 2]], -1]], Multiply[Log[Add[c, Multiply[d, Power[x, 3]]]], Power[Multiply[6, c, Power[q, 2]], -1]], Multiply[-1, Log[Add[Multiply[q, x], Multiply[-1, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, c, Power[q, 2]], -1]]]]
```

### 1.1.3.4 #46 `rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.4 #48, `OSR.Rubi.rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Add[a_, Multiply[b., Power[x_, 3]]], Sqrt[Add[c_, Multiply[d., Power[x_, 3]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[4, b, c], Multiply[-1, a, d]], 0], PosQ[c]}
result:     With[{Set[q, Rt[Multiply[d, Power[c, -1]], 3]]}, Add[Multiply[q, Atanh[Multiply[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], Power[Rt[c, 2], -1]]], Power[Multiply[9, Power[2, Multiply[2, Power[3, -1]]], b, Rt[c, 2]], -1]], Multiply[q, Atan[Multiply[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], Power[Multiply[Sqrt[3], Rt[c, 2]], -1]]], Power[Multiply[3, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], b, Rt[c, 2]], -1]], Multiply[-1, q, Atan[Multiply[Sqrt[3], Rt[c, 2], Add[1, Multiply[Power[2, Multiply[1, Power[3, -1]]], q, x]], Power[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], -1]]], Power[Multiply[3, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], b, Rt[c, 2]], -1]], Multiply[-1, q, Atanh[Multiply[Rt[c, 2], Add[1, Multiply[-1, Power[2, Multiply[1, Power[3, -1]]], q, x]], Power[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], -1]]], Power[Multiply[3, Power[2, Multiply[2, Power[3, -1]]], b, Rt[c, 2]], -1]]]]
```

### 1.1.3.4 #47 `rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.4 #48, `OSR.Rubi.rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Add[a_, Multiply[b., Power[x_, 3]]], Sqrt[Add[c_, Multiply[d., Power[x_, 3]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[4, b, c], Multiply[-1, a, d]], 0], NegQ[c]}
result:     With[{Set[q, Rt[Multiply[d, Power[c, -1]], 3]]}, Add[Multiply[-1, q, Atan[Multiply[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], Power[Rt[Multiply[-1, c], 2], -1]]], Power[Multiply[9, Power[2, Multiply[2, Power[3, -1]]], b, Rt[Multiply[-1, c], 2]], -1]], Multiply[-1, q, Atanh[Multiply[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], Power[Multiply[Sqrt[3], Rt[Multiply[-1, c], 2]], -1]]], Power[Multiply[3, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], b, Rt[Multiply[-1, c], 2]], -1]], Multiply[-1, q, Atanh[Multiply[Sqrt[3], Rt[Multiply[-1, c], 2], Add[1, Multiply[Power[2, Multiply[1, Power[3, -1]]], q, x]], Power[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], -1]]], Power[Multiply[3, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], b, Rt[Multiply[-1, c], 2]], -1]], Multiply[-1, q, Atan[Multiply[Rt[Multiply[-1, c], 2], Add[1, Multiply[-1, Power[2, Multiply[1, Power[3, -1]]], q, x]], Power[Sqrt[Add[c, Multiply[d, Power[x, 3]]]], -1]]], Power[Multiply[3, Power[2, Multiply[2, Power[3, -1]]], b, Rt[Multiply[-1, c], 2]], -1]]]]
```

### 1.1.3.4 #49 `rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.7 #29, `OSR.Rubi.rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules029To031OfLinearAndSqrtCubicBinomialInClosedForm` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Add[c_, Multiply[d., Power[x_, 3]]], Sqrt[Add[a_, Multiply[b., Power[x_, 3]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 20, a, b, c, d], Multiply[-1, 8, Power[a, 2], Power[d, 2]]], 0], PosQ[a]}
result:     With[{Set[q, Rt[Multiply[b, Power[a, -1]], 3]], Set[r, Simplify[Multiply[Add[Multiply[b, c], Multiply[-1, 10, a, d]], Power[Multiply[6, a, d], -1]]]]}, Add[Multiply[-1, q, Add[2, Multiply[-1, r]], Atan[Multiply[Add[1, Multiply[-1, r]], Sqrt[Add[a, Multiply[b, Power[x, 3]]]], Power[Multiply[Sqrt[2], Rt[a, 2], Power[r, Multiply[3, Power[2, -1]]]], -1]]], Power[Multiply[3, Sqrt[2], Rt[a, 2], d, Power[r, Multiply[3, Power[2, -1]]]], -1]], Multiply[-1, q, Add[2, Multiply[-1, r]], Atan[Multiply[Rt[a, 2], Sqrt[r], Add[1, r], Add[1, Multiply[q, x]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]]], Power[Multiply[2, Sqrt[2], Rt[a, 2], d, Power[r, Multiply[3, Power[2, -1]]]], -1]], Multiply[-1, q, Add[2, Multiply[-1, r]], Atanh[Multiply[Rt[a, 2], Add[1, Multiply[-1, r]], Sqrt[r], Add[1, Multiply[q, x]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]]], Power[Multiply[6, Sqrt[2], Rt[a, 2], d, Sqrt[r]], -1]], Multiply[-1, q, Add[2, Multiply[-1, r]], Atanh[Multiply[Rt[a, 2], Sqrt[r], Add[1, r, Multiply[-1, 2, q, x]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]]], Power[Multiply[3, Sqrt[2], Rt[a, 2], d, Sqrt[r]], -1]]]]
```

### 1.1.3.4 #50 `rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.7 #31, `OSR.Rubi.rubi01_01_03_07Rule031LinearOverSqrtCubicBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules029To031OfLinearAndSqrtCubicBinomialInClosedForm` (similarity 0.69).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Add[c_, Multiply[d., Power[x_, 3]]], Sqrt[Add[a_, Multiply[b., Power[x_, 3]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[Power[b, 2], Power[c, 2]], Multiply[-1, 20, a, b, c, d], Multiply[-1, 8, Power[a, 2], Power[d, 2]]], 0], NegQ[a]}
result:     With[{Set[q, Rt[Multiply[b, Power[a, -1]], 3]], Set[r, Simplify[Multiply[Add[Multiply[b, c], Multiply[-1, 10, a, d]], Power[Multiply[6, a, d], -1]]]]}, Add[Multiply[q, Add[2, Multiply[-1, r]], Atanh[Multiply[Add[1, Multiply[-1, r]], Sqrt[Add[a, Multiply[b, Power[x, 3]]]], Power[Multiply[Sqrt[2], Rt[Multiply[-1, a], 2], Power[r, Multiply[3, Power[2, -1]]]], -1]]], Power[Multiply[3, Sqrt[2], Rt[Multiply[-1, a], 2], d, Power[r, Multiply[3, Power[2, -1]]]], -1]], Multiply[-1, q, Add[2, Multiply[-1, r]], Atanh[Multiply[Rt[Multiply[-1, a], 2], Sqrt[r], Add[1, r], Add[1, Multiply[q, x]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]]], Power[Multiply[2, Sqrt[2], Rt[Multiply[-1, a], 2], d, Power[r, Multiply[3, Power[2, -1]]]], -1]], Multiply[-1, q, Add[2, Multiply[-1, r]], Atan[Multiply[Rt[Multiply[-1, a], 2], Add[1, Multiply[-1, r]], Sqrt[r], Add[1, Multiply[q, x]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]]], Power[Multiply[6, Sqrt[2], Rt[Multiply[-1, a], 2], d, Sqrt[r]], -1]], Multiply[-1, q, Add[2, Multiply[-1, r]], Atan[Multiply[Rt[Multiply[-1, a], 2], Sqrt[r], Add[1, r, Multiply[-1, 2, q, x]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]]], Power[Multiply[3, Sqrt[2], Rt[Multiply[-1, a], 2], d, Sqrt[r]], -1]]]]
```
