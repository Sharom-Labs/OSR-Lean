# Chapter04.Section04_01_10.ProofsRule007SinOverLinearClosedForm: 4.1.10 (c+d x)^m (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_10/ProofsRule007SinOverLinearClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.10 #7 `rubi04_01_10Rule007SinOverLinearClosedForm` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_10Rule007SinOverLinearClosedForm_holds_real_integer_exponents`, `rubi04_01_10Rule007SinOverLinearClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions CosIntegral.
- Closest proved rule: 4.1.10 #7, `OSR.Rubi.rubi04_01_10Rule007SinOverLinearClosedFormAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_10.ProofsOffCutIntegralFunctions` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[sin[Add[e., Multiply[f., x_]]], Power[Add[c., Multiply[d., x_]], -1]], x_symbol]
conditions: {FreeQ[{c, d, e, f}, x], EqQ[Add[Multiply[d, Add[e, Multiply[-1, Pi, Power[2, -1]]]], Multiply[-1, c, f]], 0]}
result:     Multiply[CosIntegral[Add[e, Multiply[-1, Pi, Power[2, -1]], Multiply[f, x]]], Power[d, -1]]
```
