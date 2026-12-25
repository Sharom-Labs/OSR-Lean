# Chapter01.Section01_04_03.ProofsRules001To027ByExpansion: 1.4.3 Miscellaneous algebraic functions

File: `OSR/Rubi/Chapter01/Section01_04_03/ProofsRules001To027ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.4.3 #12 `rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.4.3 #41, `OSR.Rubi.rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 0.83).
- Finding: Same pattern, guards and result as integration.rubi01_04_03Rule012LinearTimesSqrtOfSumOfXAndSqrtQuadraticClosedFormCopyFrom01_03_03.

```
pattern:    Int[Multiply[Add[g., Multiply[h., x_]], Sqrt[Add[d., Multiply[e., x_], Multiply[f., Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], EqQ[Add[Power[Add[Multiply[e, g], Multiply[-1, d, h]], 2], Multiply[-1, Power[f, 2], Add[Multiply[c, Power[g, 2]], Multiply[-1, b, g, h], Multiply[a, Power[h, 2]]]]], 0], EqQ[Add[Multiply[2, Power[e, 2], g], Multiply[-1, 2, d, e, h], Multiply[-1, Power[f, 2], Add[Multiply[2, c, g], Multiply[-1, b, h]]]], 0]}
result:     Multiply[2, Add[Multiply[f, Add[Multiply[5, b, c, Power[g, 2]], Multiply[-1, 2, Power[b, 2], g, h], Multiply[-1, 3, a, c, g, h], Multiply[2, a, b, Power[h, 2]]]], Multiply[c, f, Add[Multiply[10, c, Power[g, 2]], Multiply[-1, b, g, h], Multiply[a, Power[h, 2]]], x], Multiply[9, Power[c, 2], f, g, h, Power[x, 2]], Multiply[3, Power[c, 2], f, Power[h, 2], Power[x, 3]], Multiply[-1, Add[Multiply[e, g], Multiply[-1, d, h]], Add[Multiply[5, c, g], Multiply[-1, 2, b, h], Multiply[c, h, x]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]]], Power[Multiply[15, Power[c, 2], f, Add[g, Multiply[h, x]]], -1], Sqrt[Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]]]]]
```
