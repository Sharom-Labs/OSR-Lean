# Chapter01.Section01_02_02_07.ProofsVersion4_16Rules010To016: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsVersion4_16Rules010To016.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.7 #10 `rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_complex_integer_exponents`, `rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.7 #10, `OSR.Rubi.rubi01_02_02_07Version4_16Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsVersion4_16Rules010To016` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e, A, B}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], EqQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Multiply[A, Subst[Int[Multiply[1, Power[Add[d, Multiply[2, a, e, Power[x, 2]]], -1]], x], x, Multiply[x, Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]]]]
```
