# Chapter01.Section01_03_02.Proofs: 1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p

File: `OSR/Rubi/Chapter01/Section01_03_02/Proofs.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.3.2 #17 `rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_real_integer_exponents`, `rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.3.2 #13, `OSR.Rubi.rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuarticCounterexamples` (similarity 0.77).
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
- Closest proved rule: 1.3.2 #13, `OSR.Rubi.rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuarticCounterexamples` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[f_, Multiply[g., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., x_], Multiply[d., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]], Multiply[b., Power[x_, 3]], Multiply[a., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[b, d], Multiply[-1, a, e]], 0], EqQ[Add[f, g], 0], NegQ[Multiply[Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]]]}
result:     Multiply[-1, a, f, Power[Multiply[d, Rt[Multiply[-1, Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]], 2]], -1], Atanh[Multiply[Add[Multiply[a, b], Multiply[Add[Multiply[4, Power[a, 2]], Power[b, 2], Multiply[-1, 2, a, c]], x], Multiply[a, b, Power[x, 2]]], Power[Multiply[2, Rt[Multiply[-1, Power[a, 2], Add[Multiply[2, a], Multiply[-1, c]]], 2], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]], Multiply[b, Power[x, 3]], Multiply[a, Power[x, 4]]]]], -1]]]]
```
