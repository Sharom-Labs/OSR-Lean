# Chapter01.Section01_02_01_01.ProofsVersion4_16Rules007To012: 1.2.1.1 (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_01/ProofsVersion4_16Rules007To012.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.1 #12 `rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution_holds_complex_integer_exponents`, `rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.1 #12, `OSR.Rubi.rubi01_02_01_01Version4_16Rule012OneOverSqrtQuadraticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsVersion4_16Rules007To012` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[2, Subst[Int[Multiply[1, Power[Add[Multiply[4, c], Multiply[-1, Power[x, 2]]], -1]], x], x, Multiply[Add[b, Multiply[2, c, x]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]]]]
```
