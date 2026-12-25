# Chapter01.Section01_01_01_02.ProofsReductions: 1.1.1.2 (a+b x)^m (c+d x)^n

File: `OSR/Rubi/Chapter01/Section01_01_01_02/ProofsReductions.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.1.2 #18 `rubi01_01_01_02Rule018TwoLinearPowersReduction` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_complex_integer_exponents`, `rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.2 #18, `OSR.Rubi.rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsReductions` (similarity 1.0).
- Finding: range: the statement has EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[m, Multiply[-1, n]], 1], NeQ[d, 0], and NeQ[Add[n, 1], 0] in place of RUBI's tests (EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]; EqQ[Add[m, Multiply[-1, n]], 1]; GtQ[m, 0]; Or[IntegerQ[m], And[GtQ[a,…

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., x_]], m_], Power[Add[c_, Multiply[d., x_]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, m, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[m, Multiply[-1, n]], 1], GtQ[m, 0], Or[IntegerQ[m], And[GtQ[a, 0], GtQ[c, 0]]]}
result:     Add[Multiply[Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 2]]], m], Power[Multiply[2, d, m], -1]], Star[a, Int[Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 2]]], n], x]]]
```
