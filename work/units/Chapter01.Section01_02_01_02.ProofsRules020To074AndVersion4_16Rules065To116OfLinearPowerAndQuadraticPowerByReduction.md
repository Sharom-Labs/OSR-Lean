# Chapter01.Section01_02_01_02.ProofsRules020To074AndVersion4_16Rules065To116OfLinearPowerAndQuadraticPowerByReduction: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsRules020To074AndVersion4_16Rules065To116OfLinearPowerAndQuadraticPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.2 #48 `rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction_holds_real_integer_exponents`, `rubi01_02_01_02Rule048OneOverProductOfLinearAndQuadraticReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #50, `OSR.Rubi.rubi01_02_01_02Rule050LinearPowerOverQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsRelease` (similarity 0.86).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d., Multiply[e., x_]], Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x]}
result:     Add[Multiply[e, Log[RemoveContent[Add[d, Multiply[e, x]], x]], Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1]], Star[Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1]], Int[Multiply[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```
