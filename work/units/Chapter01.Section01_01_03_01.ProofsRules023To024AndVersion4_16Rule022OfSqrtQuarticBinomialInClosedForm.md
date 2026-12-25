# Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.3.1 #22 `rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.1.3.1 #22, `OSR.Rubi.rubi01_01_03_01Version4_16Rule022OneOverSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], NegQ[Multiply[b, Power[a, -1]]], GtQ[a, 0]}
result:     Multiply[EllipticF[Asin[Multiply[Rt[Multiply[-1, b], 4], x, Power[Rt[a, 4], -1]]], -1], Power[Multiply[Rt[a, 4], Rt[Multiply[-1, b], 4]], -1]]
```

### 1.1.3.1 #23 `rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.1.3.1 #23, `OSR.Rubi.rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PosQ[Multiply[b, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[b, Power[a, -1]], 4]]}, Multiply[Add[1, Multiply[Power[q, 2], Power[x, 2]]], Sqrt[Multiply[Add[a, Multiply[b, Power[x, 4]]], Power[Multiply[a, Power[Add[1, Multiply[Power[q, 2], Power[x, 2]]], 2]], -1]]], Power[Multiply[2, q, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1], EllipticF[Multiply[2, Atan[Multiply[q, x]]], Multiply[1, Power[2, -1]]]]]
```
