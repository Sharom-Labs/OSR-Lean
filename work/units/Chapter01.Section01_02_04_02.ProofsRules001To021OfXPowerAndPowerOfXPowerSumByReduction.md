# Chapter01.Section01_02_04_02.ProofsRules001To021OfXPowerAndPowerOfXPowerSumByReduction: 1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_02/ProofsRules001To021OfXPowerAndPowerOfXPowerSumByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.4.2 #7 `rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction_holds_real_integer_exponents`, `rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p, q, r): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.4.2 #16, `OSR.Rubi.rubi01_02_04_02Rule016XPowerTimesPowerOfXPowerSumReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_04_02.ProofsReductions` (similarity 0.98).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], RationalQ[m, p, q], EqQ[Add[m, Multiply[p, Add[n, Multiply[-1, 1]]], Multiply[-1, 1]], 0]}
result:     Add[Multiply[Power[x, Add[m, Multiply[-1, n]]], Power[Add[Multiply[a, Power[x, Add[n, Multiply[-1, 1]]]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[n, 1]]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[2, c], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 1]]], Power[Add[Multiply[a, Power[x, Add[n, Multiply[-1, 1]]]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[n, 1]]]], p]], x]]]]
```
