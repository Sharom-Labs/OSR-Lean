# Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsVersion4_16Rules057To067OfLinearPower.lean`. Claimed by: dtj2000.
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.2 #68 `rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.5 #21, `OSR.Rubi.rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsQuadraticCubeRootAbsoluteLogarithms` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[c., Power[x_, 2]]], Multiply[1, Power[4, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[2, a, Power[e, 2]]], 0], LtQ[a, 0]}
result:     Add[Multiply[1, Power[Multiply[2, Power[Multiply[-1, a], Multiply[1, Power[4, -1]]], e], -1], Atan[Multiply[Power[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]], Power[Add[1, Multiply[-1, c, d, x, Power[Multiply[2, a, e], -1]], Multiply[-1, Sqrt[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]]]]], -1]]]], Multiply[1, Power[Multiply[4, Power[Multiply[-1, a], Multiply[1, Power[4, -1]]], e], -1], Log[Multiply[Add[1, Multiply[-1, c, d, x, Power[Multiply[2, a, e], -1]], Sqrt[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]]], Multiply[-1, Power[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]]]], Power[Add[1, Multiply[-1, c, d, x, Power[Multiply[2, a, e], -1]], Sqrt[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]]], Power[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]]], -1]]]]]
```
