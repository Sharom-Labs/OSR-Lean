# Chapter01.Section01_02_01_03.ProofsRules081To100: 1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_03/ProofsRules081To100.lean`. Claimed by: csp256.
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.3 #102 `rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting_holds_real_integer_exponents`, `rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.3 #108, `OSR.Rubi.rubi01_02_01_03Rule108SqrtLinearOverProductOfLinearAndSqrtQuadraticExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsReductionsRelease` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d., Multiply[e., x_]], Sqrt[Add[f., Multiply[g., x_]]], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[b, Multiply[-1, q], Multiply[2, c, x]]], Sqrt[Add[b, q, Multiply[2, c, x]]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, x]], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[b, Multiply[-1, q], Multiply[2, c, x]]], Sqrt[Add[b, q, Multiply[2, c, x]]]], -1]], x]]]
```
