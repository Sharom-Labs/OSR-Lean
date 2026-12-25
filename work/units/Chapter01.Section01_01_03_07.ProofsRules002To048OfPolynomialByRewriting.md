# Chapter01.Section01_01_03_07.ProofsRules002To048OfPolynomialByRewriting: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsRules002To048OfPolynomialByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.3.7 #8 `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real_integer_exponents`, `rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.3.7 #14, `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficients` (similarity 0.7).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[P4_, Power[Power[Add[a_, Multiply[b., Power[x_, 4]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PolyQ[P4, x, 4], EqQ[Coeff[P4, x, 2], 0]}
result:     With[{Set[d, Coeff[P4, x, 0]], Set[e, Coeff[P4, x, 1]], Set[f, Coeff[P4, x, 3]], Set[g, Coeff[P4, x, 4]]}, Condition[Multiply[-1, Add[Multiply[a, f], Multiply[2, a, g, x], Multiply[-1, b, e, Power[x, 2]]], Power[Multiply[2, a, b, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]], EqQ[Add[Multiply[b, d], Multiply[a, g]], 0]]]
```

### 1.1.3.7 #9 `rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real_integer_exponents`, `rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.3.7 #14, `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficients` (similarity 0.66).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[P6_, Power[Power[Add[a_, Multiply[b., Power[x_, 4]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PolyQ[P6, x, 6], EqQ[Coeff[P6, x, 1], 0], EqQ[Coeff[P6, x, 5], 0]}
result:     With[{Set[d, Coeff[P6, x, 0]], Set[e, Coeff[P6, x, 2]], Set[f, Coeff[P6, x, 3]], Set[g, Coeff[P6, x, 4]], Set[h, Coeff[P6, x, 6]]}, Condition[Multiply[-1, Add[Multiply[a, f], Multiply[-1, 2, b, d, x], Multiply[-1, 2, a, h, Power[x, 3]]], Power[Multiply[2, a, b, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]], And[EqQ[Add[Multiply[b, e], Multiply[-1, 3, a, h]], 0], EqQ[Add[Multiply[b, d], Multiply[a, g]], 0]]]]
```
