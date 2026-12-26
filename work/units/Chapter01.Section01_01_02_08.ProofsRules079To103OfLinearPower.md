# Chapter01.Section01_01_02_08.ProofsRules079To103OfLinearPower: 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_08/ProofsRules079To103OfLinearPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.8 #85 `rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_holds_real_integer_exponents`, `rubi01_01_02_08Rule085XOverProductOfLinearAndQuadraticBinomialToThreeFourthsClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #29, `OSR.Rubi.rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules033To050ByExpansion` (similarity 0.9).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, Power[c, 2]], Multiply[2, a, Power[d, 2]]], 0], NegQ[a]}
result:     With[{Set[q, Rt[Multiply[-1, a], 4]]}, Add[Multiply[c, Power[Multiply[2, Power[d, 2], Power[q, 3]], -1], Atan[Multiply[c, q, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]], Power[Add[Multiply[Power[q, 2], Add[c, Multiply[d, x]]], Multiply[-1, c, Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], -1]]]], Multiply[c, Power[Multiply[2, Power[d, 2], Power[q, 3]], -1], Atanh[Multiply[c, q, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]], Power[Add[Multiply[Power[q, 2], Add[c, Multiply[d, x]]], Multiply[c, Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], -1]]]]]]
```
