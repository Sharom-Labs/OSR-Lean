# Chapter04.Section04_07_01.ProofsRules001To025ByRewriting: 4.7.1 Sine normalization rules

File: `OSR/Rubi/Chapter04/Section04_07_01/ProofsRules001To025ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.7.1 #7 `rubi04_07_01Rule007FunctionTimesTanPowerRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_01Rule007FunctionTimesTanPowerRewriting_holds_real_integer_exponents`, `rubi04_07_01Rule007FunctionTimesTanPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.1 #1, `OSR.Rubi.rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_07_01.ProofsRules001To025ByRewriting` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., tan[Add[a., Multiply[b., x_]]]], m.]], x_symbol]
conditions: {FreeQ[{a, b, c, m}, x], Not[IntegerQ[m]], KnownSineIntegrandQ[u, x]}
result:     Star[Multiply[Power[Multiply[c, Tan[Add[a, Multiply[b, x]]]], m], Power[Multiply[c, Cos[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Sin[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[c, Sin[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Cos[Add[a, Multiply[b, x]]]], m], -1]], x]]
```

### 4.7.1 #8 `rubi04_07_01Rule008FunctionTimesCotPowerRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_01Rule008FunctionTimesCotPowerRewriting_holds_real_integer_exponents`, `rubi04_07_01Rule008FunctionTimesCotPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.1 #4, `OSR.Rubi.rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_07_01.ProofsRules001To025ByRewriting` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.]], x_symbol]
conditions: {FreeQ[{a, b, c, m}, x], Not[IntegerQ[m]], KnownSineIntegrandQ[u, x]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[c, Sin[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Cos[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[c, Cos[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Sin[Add[a, Multiply[b, x]]]], m], -1]], x]]
```
