# Chapter04.Section04_07_03.ProofsRules001To024ByRewriting: 4.7.3 Secant normalization rules

File: `OSR/Rubi/Chapter04/Section04_07_03/ProofsRules001To024ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.7.3 #10 `rubi04_07_03Rule010FunctionTimesCotPowerRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_03Rule010FunctionTimesCotPowerRewriting_holds_real_integer_exponents`, `rubi04_07_03Rule010FunctionTimesCotPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.3 #6, `OSR.Rubi.rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_07_03.ProofsRules001To024ByRewriting` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.]], x_symbol]
conditions: {FreeQ[{a, b, c, m}, x], Not[IntegerQ[m]], KnownSecantIntegrandQ[u, x]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[c, Sec[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Csc[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[c, Csc[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Sec[Add[a, Multiply[b, x]]]], m], -1]], x]]
```

### 4.7.3 #9 `rubi04_07_03Rule009FunctionTimesTanPowerRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_03Rule009FunctionTimesTanPowerRewriting_holds_real_integer_exponents`, `rubi04_07_03Rule009FunctionTimesTanPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.3 #3, `OSR.Rubi.rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_07_03.ProofsRules001To024ByRewriting` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., tan[Add[a., Multiply[b., x_]]]], m.]], x_symbol]
conditions: {FreeQ[{a, b, c, m}, x], Not[IntegerQ[m]], KnownSecantIntegrandQ[u, x]}
result:     Star[Multiply[Power[Multiply[c, Tan[Add[a, Multiply[b, x]]]], m], Power[Multiply[c, Csc[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Sec[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[c, Sec[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[c, Csc[Add[a, Multiply[b, x]]]], m], -1]], x]]
```
