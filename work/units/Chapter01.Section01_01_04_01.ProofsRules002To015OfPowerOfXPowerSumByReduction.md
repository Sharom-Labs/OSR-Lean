# Chapter01.Section01_01_04_01.ProofsRules002To015OfPowerOfXPowerSumByReduction: 1.1.4.1 (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_01/ProofsRules002To015OfPowerOfXPowerSumByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.4.1 #11 `rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction_holds_real_integer_exponents`, `rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (j, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.4.1 #3, `OSR.Rubi.rubi01_02_04_01Rule003SqrtOfXPowerSumRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_04_01.ProofsMonomialRoots` (similarity 0.83).
- Finding: independence: j, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], LtQ[Multiply[2, Add[n, Multiply[-1, 1]]], j, n]}
result:     Add[Multiply[-2, Sqrt[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]]], Power[Multiply[b, Add[n, Multiply[-1, 2]], Power[x, Add[n, Multiply[-1, 1]]]], -1]], Multiply[-1, Star[Multiply[a, Add[Multiply[2, n], Multiply[-1, j], Multiply[-1, 2]], Power[Multiply[b, Add[n, Multiply[-1, 2]]], -1]], Int[Multiply[1, Power[Multiply[Power[x, Add[n, Multiply[-1, j]]], Sqrt[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]]]], -1]], x]]]]
```
