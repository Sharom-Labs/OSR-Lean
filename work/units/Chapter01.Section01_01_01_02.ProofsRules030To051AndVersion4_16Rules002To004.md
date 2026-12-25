# Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004: 1.1.1.2 (a+b x)^m (c+d x)^n

File: `OSR/Rubi/Chapter01/Section01_01_01_02/ProofsRules030To051AndVersion4_16Rules002To004.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.1.2 #40 `rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_real_integer_exponents`, `rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.4 #39, `OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules039To076OfXPowerAndQuadraticBinomialByExpansion` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a., Multiply[b., x_]], Multiply[1, Power[3, -1]]], Power[Add[c., Multiply[d., x_]], Multiply[2, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[d, Power[b, -1]]]}
result:     With[{Set[q, Rt[Multiply[-1, d, Power[b, -1]], 3]]}, Add[Multiply[Sqrt[3], q, Power[d, -1], Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[-1, 2, q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]], -1]]]]], Multiply[q, Power[Multiply[2, d], -1], Log[Add[c, Multiply[d, x]]]], Multiply[3, q, Power[Multiply[2, d], -1], Log[Add[Multiply[q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]], -1]], 1]]]]]
```

### 1.1.1.2 #39 `rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_real_integer_exponents`, `rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.4 #39, `OSR.Rubi.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules039To076OfXPowerAndQuadraticBinomialByExpansion` (similarity 0.81).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a., Multiply[b., x_]], Multiply[1, Power[3, -1]]], Power[Add[c., Multiply[d., x_]], Multiply[2, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], PosQ[Multiply[d, Power[b, -1]]]}
result:     With[{Set[q, Rt[Multiply[d, Power[b, -1]], 3]]}, Add[Multiply[-1, Sqrt[3], q, Power[d, -1], Atan[Add[Multiply[2, q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]], -1]], Multiply[1, Power[Sqrt[3], -1]]]]], Multiply[-1, q, Power[Multiply[2, d], -1], Log[Add[c, Multiply[d, x]]]], Multiply[-1, 3, q, Power[Multiply[2, d], -1], Log[Add[Multiply[q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]], -1]], Multiply[-1, 1]]]]]]
```
