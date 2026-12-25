# Chapter01.Section01_01_04_03.ProofsRules001To007OfXPowerAndPowerOfXPowerSumByReduction: 1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_04_03/ProofsRules001To007OfXPowerAndPowerOfXPowerSumByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.4.3 #3 `rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_04_03Rule003XPowerTimesPowerOfXPowerSumTimesBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (j, jn, m, n, p): fully proved only under fractional_powers/1.
- Closest proved rule: 1.2.3.3 #8, `OSR.Rubi.rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsReductions` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, jn.]]], p_], Add[c_, Multiply[d., Power[x_, n.]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, j, m, n, p}, x], EqQ[jn, Add[j, n]], Not[IntegerQ[p]], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[a, d, Add[m, Multiply[j, p], 1]], Multiply[-1, b, c, Add[m, n, Multiply[p, Add[j, n]], 1]]], 0], Or[GtQ[e, 0], IntegersQ[j]], NeQ[Add[m, Multiply[j, p], 1], 0]}
result:     Multiply[c, Power[e, Add[j, Multiply[-1, 1]]], Power[Multiply[e, x], Add[m, Multiply[-1, j], 1]], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, Add[j, n]]]], Add[p, 1]], Power[Multiply[a, Add[m, Multiply[j, p], 1]], -1]]
```
