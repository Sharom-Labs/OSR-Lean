# Chapter04.Section04_01_01_01.ProofsRules001To040: 4.1.1.1 (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_01_01/ProofsRules001To040.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.1.1 #27 `rubi04_01_01_01Rule027OneOverLinearInSinClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule027OneOverLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_01Rule027OneOverLinearInSinClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsSubstitution` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], PosQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[x, Power[q, -1]], Multiply[2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, q, Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```

### 4.1.1.1 #28 `rubi04_01_01_01Rule028OneOverLinearInSinClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule028OneOverLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_01Rule028OneOverLinearInSinClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.1.1.1 #18, `OSR.Rubi.rubi04_01_01_01Rule018OneOverSqrtOfLinearInSinSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsSubstitution` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NegQ[a]}
result:     With[{Set[q, Rt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 2]]}, Add[Multiply[-1, x, Power[q, -1]], Multiply[-1, 2, Power[Multiply[d, q], -1], Atan[Multiply[b, Cos[Add[c, Multiply[d, x]]], Power[Add[a, Multiply[-1, q], Multiply[b, Sin[Add[c, Multiply[d, x]]]]], -1]]]]]]
```
