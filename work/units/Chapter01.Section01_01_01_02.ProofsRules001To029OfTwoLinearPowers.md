# Chapter01.Section01_01_01_02.ProofsRules001To029OfTwoLinearPowers: 1.1.1.2 (a+b x)^m (c+d x)^n

File: `OSR/Rubi/Chapter01/Section01_01_01_02/ProofsRules001To029OfTwoLinearPowers.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.1.2 #9 `rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.2 #21, `OSR.Rubi.rubi01_01_01_02Version4_16Rule021OneOverTwoSqrtsOfLinearClosedForm_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsVersion4_16Rules010To023OfTwoLinearPowers` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_]]], Sqrt[Add[c_, Multiply[d., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], GtQ[a, 0], GtQ[Multiply[d, Power[b, -1]], 0]}
result:     Multiply[Acosh[Multiply[b, x, Power[a, -1]]], Power[Multiply[b, Sqrt[Multiply[d, Power[b, -1]]]], -1]]
```
