# Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.3 #48 `rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #48, `OSR.Rubi.rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], PosQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 4]]}, Condition[Add[Multiply[-1, d, x, Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[a, Add[1, Multiply[Power[q, 2], Power[x, 2]]]], -1]], Multiply[d, Add[1, Multiply[Power[q, 2], Power[x, 2]]], Sqrt[Multiply[Add[a, Multiply[c, Power[x, 4]]], Power[Multiply[a, Power[Add[1, Multiply[Power[q, 2], Power[x, 2]]], 2]], -1]]], Power[Multiply[q, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], EllipticE[Multiply[2, Atan[Multiply[q, x]]], Multiply[1, Power[2, -1]]]]], EqQ[Add[e, Multiply[d, Power[q, 2]]], 0]]]
```
