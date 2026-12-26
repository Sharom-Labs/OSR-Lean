# Chapter04.Section04_05_02_02.ProofsRules001To025OfCsc: 4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_02/ProofsRules001To025OfCsc.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.2.2 #3 `rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_real_integer_exponents`, `rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.5.2.2 #3, `OSR.Rubi.rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsCosecantRootLogarithm` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Multiply[a, c, Log[Add[1, Multiply[b, Power[a, -1], Csc[Add[e, Multiply[f, x]]]]]], Cot[Add[e, Multiply[f, x]]], Power[Multiply[b, f, Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```
