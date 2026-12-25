# Chapter01.Section01_01_02_07.ProofsRules027To047OfLinearPowerAndQuadraticBinomialPower: 1.1.2.7 (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_07/ProofsRules027To047OfLinearPowerAndQuadraticBinomialPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.7 #29 `rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction_holds_real_integer_exponents`, `rubi01_01_02_07Rule029OneOverProductOfLinearAndQuadraticBinomialReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #68, `OSR.Rubi.rubi01_02_01_02Rule068LinearTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsRelease` (similarity 0.88).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[c_, Multiply[d., x_]], Add[a_, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x]}
result:     Add[Multiply[d, Log[RemoveContent[Add[c, Multiply[d, x]], x]], Power[Add[Multiply[b, Power[c, 2]], Multiply[a, Power[d, 2]]], -1]], Star[Multiply[b, Power[Add[Multiply[b, Power[c, 2]], Multiply[a, Power[d, 2]]], -1]], Int[Multiply[Add[c, Multiply[-1, d, x]], Power[Add[a, Multiply[b, Power[x, 2]]], -1]], x]]]
```
