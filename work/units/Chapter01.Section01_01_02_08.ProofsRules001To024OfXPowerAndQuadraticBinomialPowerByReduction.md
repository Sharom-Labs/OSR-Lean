# Chapter01.Section01_01_02_08.ProofsRules001To024OfXPowerAndQuadraticBinomialPowerByReduction: 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_08/ProofsRules001To024OfXPowerAndQuadraticBinomialPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.8 #9 `rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction_holds_real_integer_exponents`, `rubi01_01_02_08Rule009LinearSquaredOverProductOfXAndQuadraticBinomialReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 1.1.2.8 #43, `OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules026To051OfQuadraticBinomialPowerAndXPowerByReduction` (similarity 0.9).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], 2], Power[Multiply[x_, Add[a_, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x]}
result:     Add[Multiply[Power[c, 2], Power[a, -1], Log[x]], Star[Multiply[2, c, d], Int[Multiply[1, Power[Add[a, Multiply[b, Power[x, 2]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, Power[c, 2]], Multiply[-1, a, Power[d, 2]]], Power[a, -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]]], -1]], x]]]]
```
