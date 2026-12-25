# Chapter01.Section01_03_02.Proofs: 1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p

File: `OSR/Rubi/Chapter01/Section01_03_02/Proofs.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

6 open rules, easiest first.
### 1.3.2 #17 `rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.7 #7, `OSR.Rubi.rubi01_02_02_07Rule007QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[f_, Multiply[g., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., x_], Multiply[d., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[b., Power[x_, 3]], Multiply[a., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, d], Multiply[-1, a, e]], 0], EqQ[Add[f, g], 0], PosQ[Multiply[Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]]]}
result:     Multiply[a, f, Power[Multiply[d, Rt[Multiply[Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]], 2]], -1], Atan[Multiply[Add[Multiply[a, b], Multiply[Add[Multiply[4, Power[a, 2]], Power[b, 2], Multiply[-1, 2, a, c]], x], Multiply[a, b, Power[x, 2]]], Power[Multiply[2, Rt[Multiply[Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]], 2], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]], Multiply[b, Power[x, 3]], Multiply[a, Power[x, 4]]]]], -1]]]]
```

### 1.3.2 #18 `rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.7 #7, `OSR.Rubi.rubi01_02_02_07Rule007QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[f_, Multiply[g., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., x_], Multiply[d., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[b., Power[x_, 3]], Multiply[a., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, d], Multiply[-1, a, e]], 0], EqQ[Add[f, g], 0], NegQ[Multiply[Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]]]}
result:     Multiply[-1, a, f, Power[Multiply[d, Rt[Multiply[-1, Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]], 2]], -1], Atanh[Multiply[Add[Multiply[a, b], Multiply[Add[Multiply[4, Power[a, 2]], Power[b, 2], Multiply[-1, 2, a, c]], x], Multiply[a, b, Power[x, 2]]], Power[Multiply[2, Rt[Multiply[-1, Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]], 2], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]], Multiply[b, Power[x, 3]], Multiply[a, Power[x, 4]]]]], -1]]]]
```

### 1.3.2 #11 `rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.4 #37, `OSR.Rubi.rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules028To052OfXPower` (similarity 0.79).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[A., Multiply[C., Power[x_, 2]]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[d., Power[x_, 3]], Multiply[e., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, A, C}, x], EqQ[Add[Multiply[b, C], Multiply[A, d]], 0], EqQ[Add[Multiply[a, Power[C, 2]], Multiply[-1, Power[A, 2], e]], 0], PosQ[Multiply[C, Add[Multiply[-8, A, Power[e, 2]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]]]}
result:     With[{Set[q, Rt[Multiply[C, Add[Multiply[-8, A, Power[e, 2]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]], 2]]}, Add[Multiply[-2, Power[C, 2], Power[q, -1], Atanh[Multiply[C, Add[d, Multiply[2, e, x]], Power[q, -1]]]], Multiply[2, Power[C, 2], Power[q, -1], Atanh[Multiply[C, Add[Multiply[A, d], Multiply[-1, 2, Add[Multiply[c, C], Multiply[A, e]], x], Multiply[-1, 2, C, d, Power[x, 2]], Multiply[-1, 2, C, e, Power[x, 3]]], Power[Multiply[A, q], -1]]]]]]
```

### 1.3.2 #13 `rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.7 #11, `OSR.Rubi.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsReductions` (similarity 0.78).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[A., Multiply[C., Power[x_, 2]]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[d., Power[x_, 3]], Multiply[e., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, A, C}, x], EqQ[Add[Multiply[b, C], Multiply[A, d]], 0], EqQ[Add[Multiply[a, Power[C, 2]], Multiply[-1, Power[A, 2], e]], 0], NegQ[Multiply[C, Add[Multiply[-8, A, Power[e, 2]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]]]}
result:     With[{Set[q, Rt[Multiply[-1, C, Add[Multiply[-8, A, Power[e, 2]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]], 2]]}, Add[Multiply[2, Power[C, 2], Power[q, -1], Atan[Multiply[Add[Multiply[C, d], Multiply[2, C, e, x]], Power[q, -1]]]], Multiply[-1, 2, Power[C, 2], Power[q, -1], Atan[Multiply[-1, C, Add[Multiply[-1, A, d], Multiply[2, Add[Multiply[c, C], Multiply[A, e]], x], Multiply[2, C, d, Power[x, 2]], Multiply[2, C, e, Power[x, 3]]], Power[Multiply[A, q], -1]]]]]]
```

### 1.3.2 #10 `rubi01_03_02Rule010QuadraticOverQuarticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule010QuadraticOverQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule010QuadraticOverQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.3.2 #16, `OSR.Rubi.rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsSubstitutions` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[A., Multiply[B., x_], Multiply[C., Power[x_, 2]]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[d., Power[x_, 3]], Multiply[e., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, A, B, C}, x], EqQ[Add[Multiply[Power[B, 2], d], Multiply[2, C, Add[Multiply[b, C], Multiply[A, d]]], Multiply[-1, 2, B, Add[Multiply[c, C], Multiply[2, A, e]]]], 0], EqQ[Add[Multiply[2, Power[B, 2], c, C], Multiply[-1, 8, a, Power[C, 3]], Multiply[-1, Power[B, 3], d], Multiply[-1, 4, A, B, C, d], Multiply[4, A, Add[Power[B, 2], Multiply[2, A, C]], e]], 0], PosQ[Multiply[C, Add[Multiply[2, e, Add[Multiply[B, d], Multiply[-1, 4, A, e]]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]]]}
result:     With[{Set[q, Rt[Multiply[C, Add[Multiply[2, e, Add[Multiply[B, d], Multiply[-1, 4, A, e]]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]], 2]]}, Add[Multiply[-2, Power[C, 2], Power[q, -1], Atanh[Multiply[Add[Multiply[C, d], Multiply[-1, B, e], Multiply[2, C, e, x]], Power[q, -1]]]], Multiply[2, Power[C, 2], Power[q, -1], Atanh[Multiply[C, Add[Multiply[4, B, c, C], Multiply[-1, 3, Power[B, 2], d], Multiply[-1, 4, A, C, d], Multiply[12, A, B, e], Multiply[4, C, Add[Multiply[2, c, C], Multiply[-1, B, d], Multiply[2, A, e]], x], Multiply[4, C, Add[Multiply[2, C, d], Multiply[-1, B, e]], Power[x, 2]], Multiply[8, Power[C, 2], e, Power[x, 3]]], Power[Multiply[q, Add[Power[B, 2], Multiply[-1, 4, A, C]]], -1]]]]]]
```

### 1.3.2 #12 `rubi01_03_02Rule012QuadraticOverQuarticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule012QuadraticOverQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule012QuadraticOverQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.3.2 #16, `OSR.Rubi.rubi01_03_02Rule016LinearOverSqrtQuarticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsSubstitutions` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[A., Multiply[B., x_], Multiply[C., Power[x_, 2]]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[d., Power[x_, 3]], Multiply[e., Power[x_, 4]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, A, B, C}, x], EqQ[Add[Multiply[Power[B, 2], d], Multiply[2, C, Add[Multiply[b, C], Multiply[A, d]]], Multiply[-1, 2, B, Add[Multiply[c, C], Multiply[2, A, e]]]], 0], EqQ[Add[Multiply[2, Power[B, 2], c, C], Multiply[-1, 8, a, Power[C, 3]], Multiply[-1, Power[B, 3], d], Multiply[-1, 4, A, B, C, d], Multiply[4, A, Add[Power[B, 2], Multiply[2, A, C]], e]], 0], NegQ[Multiply[C, Add[Multiply[2, e, Add[Multiply[B, d], Multiply[-1, 4, A, e]]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]]]}
result:     With[{Set[q, Rt[Multiply[-1, C, Add[Multiply[2, e, Add[Multiply[B, d], Multiply[-1, 4, A, e]]], Multiply[C, Add[Power[d, 2], Multiply[-1, 4, c, e]]]]], 2]]}, Add[Multiply[2, Power[C, 2], Power[q, -1], Atan[Multiply[Add[Multiply[C, d], Multiply[-1, B, e], Multiply[2, C, e, x]], Power[q, -1]]]], Multiply[-1, 2, Power[C, 2], Power[q, -1], Atan[Multiply[C, Add[Multiply[4, B, c, C], Multiply[-1, 3, Power[B, 2], d], Multiply[-1, 4, A, C, d], Multiply[12, A, B, e], Multiply[4, C, Add[Multiply[2, c, C], Multiply[-1, B, d], Multiply[2, A, e]], x], Multiply[4, C, Add[Multiply[2, C, d], Multiply[-1, B, e]], Power[x, 2]], Multiply[8, Power[C, 2], e, Power[x, 3]]], Power[Multiply[q, Add[Power[B, 2], Multiply[-1, 4, A, C]]], -1]]]]]]
```
