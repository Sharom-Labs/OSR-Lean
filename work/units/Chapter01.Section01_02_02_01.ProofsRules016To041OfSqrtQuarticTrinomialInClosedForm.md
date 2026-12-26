# Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.2.1 #16 `rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.2.2.1 #16, `OSR.Rubi.rubi01_02_02_01Rule016OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[a, 0], GtQ[c, 0], NegQ[Multiply[e, Power[d, -1]]]}
result:     Add[Multiply[x, Power[Multiply[d, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], Multiply[-1, x, Power[Multiply[d, Sqrt[Multiply[-2, a]], Sqrt[Multiply[-1, e, Power[d, -1], Power[x, 2]]]], -1], EllipticE[Asin[Multiply[Sqrt[Multiply[-2, a]], Sqrt[Add[-1, Multiply[-1, e, Power[d, -1], Power[x, 2]]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]]], Multiply[1, Power[2, -1]]]]]
```

### 1.2.2.1 #18 `rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE, EllipticF.
- Closest proved rule: 1.2.2.1 #18, `OSR.Rubi.rubi01_02_02_01Rule018XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules016To041OfSqrtQuarticTrinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[a, 0], GtQ[c, 0], NegQ[Multiply[e, Power[d, -1]]]}
result:     Add[Multiply[-1, x, Power[Multiply[e, Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], Multiply[x, Power[Multiply[e, Sqrt[Multiply[-2, a]], Sqrt[Multiply[-1, e, Power[d, -1], Power[x, 2]]]], -1], EllipticE[Asin[Multiply[Sqrt[Multiply[-2, a]], Sqrt[Add[-1, Multiply[-1, e, Power[d, -1], Power[x, 2]]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]]], Multiply[1, Power[2, -1]]]], Multiply[-1, x, Power[Multiply[e, Sqrt[Multiply[-2, a]], Sqrt[Multiply[-1, e, Power[d, -1], Power[x, 2]]]], -1], EllipticF[Asin[Multiply[Sqrt[Multiply[-2, a]], Sqrt[Add[-1, Multiply[-1, e, Power[d, -1], Power[x, 2]]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]]], Multiply[1, Power[2, -1]]]]]
```
