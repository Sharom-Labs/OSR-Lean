# Chapter04.Section04_01_01_02.ProofsRule037CosPowerTimesPowerOfLinearInSinClosedForm: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsRule037CosPowerTimesPowerOfLinearInSinClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.1.2 #37 `rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions AppellF1.
- Closest proved rule: 4.1.1.2 #37, `OSR.Rubi.rubi04_01_01_02Rule037CosPowerTimesPowerOfLinearInSinClosedFormAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRule037CosPowerTimesPowerOfLinearInSinClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, g, p}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], ILtQ[m, 0], Not[IGtQ[Add[m, p, 1], 0]]}
result:     Multiply[g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, f, Add[m, p], Power[Multiply[-1, b, Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]], Power[Multiply[b, Add[1, Sin[Add[e, Multiply[f, x]]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], -1], AppellF1[Add[Multiply[-1, p], Multiply[-1, m]], Multiply[Add[1, Multiply[-1, p]], Power[2, -1]], Multiply[Add[1, Multiply[-1, p]], Power[2, -1]], Add[1, Multiply[-1, p], Multiply[-1, m]], Multiply[Add[a, b], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1]], Multiply[Add[a, Multiply[-1, b]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1]]]]
```
