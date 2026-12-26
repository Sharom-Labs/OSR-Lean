# Chapter01.Section01_02_02_03.ProofsRules034To106OfSqrtQuarticTrinomialAndQuadraticBinomialInClosedForm: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules034To106OfSqrtQuarticTrinomialAndQuadraticBinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.3 #43 `rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_02_03Rule043QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #45, `OSR.Rubi.rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 0.96).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Condition[Multiply[-1, a, e, Rt[Multiply[-1, Add[b, q], Power[Multiply[2, a], -1]], 2], Sqrt[Add[1, Multiply[Add[b, q], Power[x, 2], Power[Multiply[2, a], -1]]]], Sqrt[Add[1, Multiply[Add[b, Multiply[-1, q]], Power[x, 2], Power[Multiply[2, a], -1]]]], Power[Multiply[c, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], EllipticE[Asin[Multiply[Rt[Multiply[-1, Add[b, q], Power[Multiply[2, a], -1]], 2], x]], Multiply[Add[b, Multiply[-1, q]], Power[Add[b, q], -1]]]], And[And[NegQ[Multiply[Add[b, q], Power[a, -1]]], EqQ[Add[Multiply[2, c, d], Multiply[-1, e, Add[b, q]]], 0]], Not[SimplerSqrtQ[Multiply[-1, Add[b, Multiply[-1, q]], Power[Multiply[2, a], -1]], Multiply[-1, Add[b, q], Power[Multiply[2, a], -1]]]]]]]
```
