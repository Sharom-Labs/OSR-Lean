# Chapter01.Section01_02_02_03.ProofsRules034To106OfSqrtQuarticTrinomialAndQuadraticBinomialInClosedForm: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules034To106OfSqrtQuarticTrinomialAndQuadraticBinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

7 open rules, easiest first.
### 1.2.2.3 #96 `rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #96, `OSR.Rubi.rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[e, Power[d, -1]]]}
result:     With[{Set[q, Rt[Multiply[e, Power[d, -1]], 2]]}, Multiply[c, Add[d, Multiply[e, Power[x, 2]]], Sqrt[Multiply[Power[e, 2], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Power[Multiply[c, Power[Add[d, Multiply[e, Power[x, 2]]], 2]], -1]]], Power[Multiply[2, d, Power[e, 2], q, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], EllipticE[Multiply[2, Atan[Multiply[q, x]]], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[4, c, d], -1]]]]]
```

### 1.2.2.3 #37 `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_02_03Rule037QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #48, `OSR.Rubi.rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], LtQ[a, 0], GtQ[c, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Condition[Add[Multiply[e, x, Add[q, Multiply[c, Power[x, 2]]], Power[Multiply[c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, Sqrt[2], e, q, Sqrt[Add[Multiply[-1, a], Multiply[q, Power[x, 2]]]], Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[q, -1]]], Power[Multiply[Sqrt[Multiply[-1, a]], c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], EllipticE[Asin[Multiply[x, Power[Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[1, Power[2, -1]]]]], And[EqQ[Add[Multiply[c, d], Multiply[e, q]], 0], IntegerQ[q]]]]
```

### 1.2.2.3 #47 `rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #47, `OSR.Rubi.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], PosQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 4]]}, Condition[Add[Multiply[-1, d, x, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[a, Add[1, Multiply[Power[q, 2], Power[x, 2]]]], -1]], Multiply[d, Add[1, Multiply[Power[q, 2], Power[x, 2]]], Sqrt[Multiply[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Power[Multiply[a, Power[Add[1, Multiply[Power[q, 2], Power[x, 2]]], 2]], -1]]], Power[Multiply[q, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], EllipticE[Multiply[2, Atan[Multiply[q, x]]], Add[Multiply[1, Power[2, -1]], Multiply[-1, b, Power[q, 2], Power[Multiply[4, c], -1]]]]]], EqQ[Add[e, Multiply[d, Power[q, 2]]], 0]]]
```

### 1.2.2.3 #34 `rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #47, `OSR.Rubi.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 0.97).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], GtQ[Multiply[c, Power[a, -1]], 0], LtQ[Multiply[b, Power[a, -1]], 0]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 4]]}, Condition[Add[Multiply[-1, d, x, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[a, Add[1, Multiply[Power[q, 2], Power[x, 2]]]], -1]], Multiply[d, Add[1, Multiply[Power[q, 2], Power[x, 2]]], Sqrt[Multiply[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Power[Multiply[a, Power[Add[1, Multiply[Power[q, 2], Power[x, 2]]], 2]], -1]]], Power[Multiply[q, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], EllipticE[Multiply[2, Atan[Multiply[q, x]]], Add[Multiply[1, Power[2, -1]], Multiply[-1, b, Power[q, 2], Power[Multiply[4, c], -1]]]]]], EqQ[Add[e, Multiply[d, Power[q, 2]]], 0]]]
```

### 1.2.2.3 #38 `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_02_03Rule038QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.3 #48, `OSR.Rubi.rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], LtQ[a, 0], GtQ[c, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Condition[Add[Multiply[e, x, Add[q, Multiply[c, Power[x, 2]]], Power[Multiply[c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, Sqrt[2], e, q, Sqrt[Multiply[Add[a, Multiply[-1, q, Power[x, 2]]], Power[Add[a, Multiply[q, Power[x, 2]]], -1]]], Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[q, -1]]], Power[Multiply[c, Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Sqrt[Multiply[a, Power[Add[a, Multiply[q, Power[x, 2]]], -1]]]], -1], EllipticE[Asin[Multiply[x, Power[Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[1, Power[2, -1]]]]], EqQ[Add[Multiply[c, d], Multiply[e, q]], 0]]]
```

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

### 1.2.2.3 #36 `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_02_03Rule036QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.2 #37, `OSR.Rubi.rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules037To038OfSqrtQuarticTrinomialAndXSquaredInClosedForm` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[a, 0], GtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Condition[Add[Multiply[e, x, Add[b, q, Multiply[2, c, Power[x, 2]]], Power[Multiply[2, c, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, e, q, Sqrt[Multiply[Add[Multiply[2, a], Multiply[Add[b, Multiply[-1, q]], Power[x, 2]]], Power[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], -1]]], Sqrt[Multiply[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], Power[q, -1]]], Power[Multiply[2, c, Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Sqrt[Multiply[a, Power[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], -1]]]], -1], EllipticE[Asin[Multiply[x, Power[Sqrt[Multiply[Add[Multiply[2, a], Multiply[Add[b, q], Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[Add[b, q], Power[Multiply[2, q], -1]]]]], EqQ[Add[Multiply[2, c, d], Multiply[-1, e, Add[b, Multiply[-1, q]]]], 0]]]
```
