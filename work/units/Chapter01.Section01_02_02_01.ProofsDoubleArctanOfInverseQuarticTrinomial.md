# Chapter01.Section01_02_02_01.ProofsDoubleArctanOfInverseQuarticTrinomial: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsDoubleArctanOfInverseQuarticTrinomial.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.1 #34 `rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.2.2.1 #34, `OSR.Rubi.rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsDoubleArctanOfInverseQuarticTrinomial` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], GtQ[Multiply[c, Power[a, -1]], 0], LtQ[Multiply[b, Power[a, -1]], 0]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 4]]}, Multiply[Add[1, Multiply[Power[q, 2], Power[x, 2]]], Sqrt[Multiply[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Power[Multiply[a, Power[Add[1, Multiply[Power[q, 2], Power[x, 2]]], 2]], -1]]], Power[Multiply[2, q, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], EllipticF[Multiply[2, Atan[Multiply[q, x]]], Add[Multiply[1, Power[2, -1]], Multiply[-1, b, Power[q, 2], Power[Multiply[4, c], -1]]]]]]
```
