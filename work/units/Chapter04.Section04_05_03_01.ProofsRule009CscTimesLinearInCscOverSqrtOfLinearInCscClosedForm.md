# Chapter04.Section04_05_03_01.ProofsRule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm: 4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec)

File: `OSR/Rubi/Chapter04/Section04_05_03_01/ProofsRule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.3.1 #9 `rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm_holds_real_integer_exponents`, `rubi04_05_03_01Rule009CscTimesLinearInCscOverSqrtOfLinearInCscClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 4.5.2.2 #19, `OSR.Rubi.rubi04_05_02_02Rule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRule019CscTimesSqrtOfLinearInCscOverLinearInCscClosedForm` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]], Power[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f, A, B}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Power[A, 2], Multiply[-1, Power[B, 2]]], 0]}
result:     Multiply[-2, Add[Multiply[A, b], Multiply[-1, a, B]], Rt[Add[a, Multiply[b, B, Power[A, -1]]], 2], Sqrt[Multiply[b, Add[1, Multiply[-1, Csc[Add[e, Multiply[f, x]]]]], Power[Add[a, b], -1]]], Sqrt[Multiply[-1, b, Add[1, Csc[Add[e, Multiply[f, x]]]], Power[Add[a, Multiply[-1, b]], -1]]], Power[Multiply[Power[b, 2], f, Cot[Add[e, Multiply[f, x]]]], -1], EllipticE[Asin[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[b, B, Power[A, -1]]], 2], -1]]], Multiply[Add[Multiply[a, A], Multiply[b, B]], Power[Add[Multiply[a, A], Multiply[-1, b, B]], -1]]]]
```
