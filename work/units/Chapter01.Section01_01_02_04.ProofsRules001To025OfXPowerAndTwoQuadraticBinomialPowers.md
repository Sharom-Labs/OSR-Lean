# Chapter01.Section01_01_02_04.ProofsRules001To025OfXPowerAndTwoQuadraticBinomialPowers: 1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_04/ProofsRules001To025OfXPowerAndTwoQuadraticBinomialPowers.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.1.2.4 #14 `rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.4 #14, `OSR.Rubi.rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules001To025OfXPowerAndTwoQuadraticBinomialPowers` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[4, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[-1, 2, a, d]], 0], PosQ[a]}
result:     Add[Multiply[-1, Power[Multiply[Sqrt[2], Rt[a, 4], d], -1], Atan[Multiply[Add[Power[Rt[a, 4], 2], Multiply[-1, Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], Power[Multiply[Sqrt[2], Rt[a, 4], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]], Multiply[-1, 1, Power[Multiply[Sqrt[2], Rt[a, 4], d], -1], Atanh[Multiply[Add[Power[Rt[a, 4], 2], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]], Power[Multiply[Sqrt[2], Rt[a, 4], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]]]
```

### 1.1.2.4 #17 `rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.4 #17, `OSR.Rubi.rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules001To025OfXPowerAndTwoQuadraticBinomialPowers` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[-1, 2, a, d]], 0], NegQ[Multiply[Power[b, 2], Power[a, -1]]]}
result:     Add[Multiply[-1, b, Power[Multiply[Sqrt[2], a, d, Power[Rt[Multiply[-1, Power[b, 2], Power[a, -1]], 4], 3]], -1], Atan[Multiply[Rt[Multiply[-1, Power[b, 2], Power[a, -1]], 4], x, Power[Multiply[Sqrt[2], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]], Multiply[b, Power[Multiply[Sqrt[2], a, d, Power[Rt[Multiply[-1, Power[b, 2], Power[a, -1]], 4], 3]], -1], Atanh[Multiply[Rt[Multiply[-1, Power[b, 2], Power[a, -1]], 4], x, Power[Multiply[Sqrt[2], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]]]
```

### 1.1.2.4 #16 `rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.4 #16, `OSR.Rubi.rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules001To025OfXPowerAndTwoQuadraticBinomialPowers` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[3, Power[4, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[-1, 2, a, d]], 0], PosQ[Multiply[Power[b, 2], Power[a, -1]]]}
result:     Add[Multiply[-1, b, Power[Multiply[a, d, Power[Rt[Multiply[Power[b, 2], Power[a, -1]], 4], 3]], -1], Atan[Multiply[Add[b, Multiply[Power[Rt[Multiply[Power[b, 2], Power[a, -1]], 4], 2], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], Power[Multiply[Power[Rt[Multiply[Power[b, 2], Power[a, -1]], 4], 3], x, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]], Multiply[b, Power[Multiply[a, d, Power[Rt[Multiply[Power[b, 2], Power[a, -1]], 4], 3]], -1], Atanh[Multiply[Add[b, Multiply[-1, Power[Rt[Multiply[Power[b, 2], Power[a, -1]], 4], 2], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], Power[Multiply[Power[Rt[Multiply[Power[b, 2], Power[a, -1]], 4], 3], x, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]]]
```
