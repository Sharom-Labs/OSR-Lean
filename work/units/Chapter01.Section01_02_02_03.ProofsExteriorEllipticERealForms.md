# Chapter01.Section01_02_02_03.ProofsExteriorEllipticERealForms: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsExteriorEllipticERealForms.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.2.2.3 #37 `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #37, `OSR.Rubi.rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsExteriorEllipticERealForms` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], LtQ[a, 0], GtQ[c, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Condition[Add[Multiply[e, x, Add[q, Multiply[c, Power[x, 2]]], Power[Multiply[c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, Sqrt[2], e, q, Sqrt[Add[Multiply[-1, a], Multiply[q, Power[x, 2]]]], Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[q, -1]]], Power[Multiply[Sqrt[Multiply[-1, a]], c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], EllipticE[Asin[Multiply[x, Power[Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[1, Power[2, -1]]]]], And[EqQ[Add[Multiply[c, d], Multiply[e, q]], 0], IntegerQ[q]]]]
```

### 1.2.2.3 #38 `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #38, `OSR.Rubi.rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedFormRealForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsExteriorEllipticERealForms` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], LtQ[a, 0], GtQ[c, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Condition[Add[Multiply[e, x, Add[q, Multiply[c, Power[x, 2]]], Power[Multiply[c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, Sqrt[2], e, q, Sqrt[Multiply[Add[a, Multiply[-1, q, Power[x, 2]]], Power[Add[a, Multiply[q, Power[x, 2]]], -1]]], Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[q, -1]]], Power[Multiply[c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Sqrt[Multiply[a, Power[Add[a, Multiply[q, Power[x, 2]]], -1]]]], -1], EllipticE[Asin[Multiply[x, Power[Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[1, Power[2, -1]]]]], EqQ[Add[Multiply[c, d], Multiply[e, q]], 0]]]
```

### 1.2.2.3 #36 `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #36, `OSR.Rubi.rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedFormRealForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsExteriorEllipticERealForms` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[a, 0], GtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Condition[Add[Multiply[e, x, Add[b, q, Multiply[2, c, Power[x, 2]]], Power[Multiply[2, c, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, e, q, Sqrt[Multiply[Add[Multiply[2, a], Multiply[Add[b, Multiply[-1, q]], Power[x, 2]]], Power[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], -1]]], Sqrt[Multiply[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], Power[q, -1]]], Power[Multiply[2, c, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Sqrt[Multiply[a, Power[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], -1]]]], -1], EllipticE[Asin[Multiply[x, Power[Sqrt[Multiply[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[Add[b, q], Power[Multiply[2, q], -1]]]]], EqQ[Add[Multiply[2, c, d], Multiply[-1, e, Add[b, Multiply[-1, q]]]], 0]]]
```
