# Chapter04.Section04_01_12.ProofsRules077To096: 4.1.12 (e x)^m (a+b sin(c+d x^n))^p

File: `OSR/Rubi/Chapter04/Section04_01_12/ProofsRules077To096.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.12 #96 `rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_real_integer_exponents`, `rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.6 #2, `OSR.Rubi.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_07_06.ProofsRules001To024OfLinearPowerByReduction` (similarity 0.83).
- Finding: independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Cos[Add[a., Multiply[b., Power[x_, n.]]]], p.], Sin[Add[a., Multiply[b., Power[x_, n.]]]]], x_symbol]
conditions: {FreeQ[{a, b, p}, x], LtQ[0, n, Add[m, 1]], NeQ[p, -1]}
result:     Add[Multiply[-1, Power[x, Add[m, Multiply[-1, n], 1]], Power[Cos[Add[a, Multiply[b, Power[x, n]]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[-1, n], 1], Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n]]], Power[Cos[Add[a, Multiply[b, Power[x, n]]]], Add[p, 1]]], x]]]
```

### 4.1.12 #95 `rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_real_integer_exponents`, `rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.6 #1, `OSR.Rubi.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy_holds_real` in `OSR.Rubi.Chapter04.Section04_07_06.ProofsRules001To024OfLinearPowerByReduction` (similarity 0.83).
- Finding: independence: m, n are not in the v0.1 FreeQ list, but RUBI's numeric conditions on them only hold for numbers, so the v1 rule declares them independent of x.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Sin[Add[a., Multiply[b., Power[x_, n.]]]], p.], Cos[Add[a., Multiply[b., Power[x_, n.]]]]], x_symbol]
conditions: {FreeQ[{a, b, p}, x], LtQ[0, n, Add[m, 1]], NeQ[p, -1]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, n], 1]], Power[Sin[Add[a, Multiply[b, Power[x, n]]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[Add[m, Multiply[-1, n], 1], Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n]]], Power[Sin[Add[a, Multiply[b, Power[x, n]]]], Add[p, 1]]], x]]]]
```
