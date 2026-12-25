# Chapter01.Section01_01_03_01.ProofsRules001To029: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsRules001To029.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.1 #31 `rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.3.1 #29, `OSR.Rubi.rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAnyCoefficients_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules005To029ByExpansion` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Add[Multiply[Atan[Multiply[Add[1, Multiply[2, Rt[b, 3], x, Power[Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Sqrt[3], Rt[b, 3]], -1]], Multiply[-1, Log[Add[Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]], Multiply[-1, Rt[b, 3], x]]], Power[Multiply[2, Rt[b, 3]], -1]]]
```
