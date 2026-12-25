# Chapter01.Section01_01_03_01.ProofsRules025To026OfSqrtQuarticBinomialInClosedForm: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsRules025To026OfSqrtQuarticBinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.3.1 #25 `rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_01Rule025OneOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.1.3.1 #23, `OSR.Rubi.rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], LtQ[a, 0], GtQ[b, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, b], 2]]}, Condition[Multiply[Sqrt[Add[Multiply[-1, a], Multiply[q, Power[x, 2]]]], Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[q, -1]]], Power[Multiply[Sqrt[2], Sqrt[Multiply[-1, a]], Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1], EllipticF[Asin[Multiply[x, Power[Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[1, Power[2, -1]]]], IntegerQ[q]]]
```

### 1.1.3.1 #26 `rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_01Rule026OneOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.1.3.2 #50, `OSR.Rubi.rubi01_01_03_02Rule050XFourthPowerOverSqrtBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules025To052ByExpansion` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], LtQ[a, 0], GtQ[b, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, b], 2]]}, Multiply[Sqrt[Multiply[Add[a, Multiply[-1, q, Power[x, 2]]], Power[Add[a, Multiply[q, Power[x, 2]]], -1]]], Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[q, -1]]], Power[Multiply[Sqrt[2], Sqrt[Add[a, Multiply[b, Power[x, 4]]]], Sqrt[Multiply[a, Power[Add[a, Multiply[q, Power[x, 2]]], -1]]]], -1], EllipticF[Asin[Multiply[x, Power[Sqrt[Multiply[Add[a, Multiply[q, Power[x, 2]]], Power[Multiply[2, q], -1]]], -1]]], Multiply[1, Power[2, -1]]]]]
```
