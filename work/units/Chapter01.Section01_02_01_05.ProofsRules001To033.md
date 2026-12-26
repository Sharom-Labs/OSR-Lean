# Chapter01.Section01_02_01_05.ProofsRules001To033: 1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q

File: `OSR/Rubi/Chapter01/Section01_02_01_05/ProofsRules001To033.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.5 #21 `rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.4 #16, `OSR.Rubi.rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules001To025OfXPowerAndTwoQuadraticBinomialPowers` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g_, Multiply[h., x_]], Power[Multiply[Power[Add[a_, Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[d_, Multiply[f., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, f, g, h}, x], EqQ[Add[Multiply[c, d], Multiply[3, a, f]], 0], EqQ[Add[Multiply[c, Power[g, 2]], Multiply[9, a, Power[h, 2]]], 0], GtQ[a, 0]}
result:     Add[Multiply[Sqrt[3], h, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[-1, Power[2, Multiply[2, Power[3, -1]]], Power[Add[1, Multiply[-1, 3, h, x, Power[g, -1]]], Multiply[2, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[1, Multiply[3, h, x, Power[g, -1]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Multiply[Power[2, Multiply[2, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], f], -1]], Multiply[h, Log[Add[d, Multiply[f, Power[x, 2]]]], Power[Multiply[Power[2, Multiply[5, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], f], -1]], Multiply[-1, 3, h, Log[Add[Power[Add[1, Multiply[-1, 3, h, x, Power[g, -1]]], Multiply[2, Power[3, -1]]], Multiply[Power[2, Multiply[1, Power[3, -1]]], Power[Add[1, Multiply[3, h, x, Power[g, -1]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[Power[2, Multiply[5, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], f], -1]]]
```
