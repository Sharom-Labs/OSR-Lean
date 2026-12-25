# Chapter04.Section04_01_01_02.ProofsRule032CosPowerTimesPowerOfLinearInSinClosedForm: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsRule032CosPowerTimesPowerOfLinearInSinClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.1.2 #32 `rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm_holds_complex_integer_exponents`, `rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 4.1.1.2 #32, `OSR.Rubi.rubi04_01_01_02Rule032CosPowerTimesPowerOfLinearInSinClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRule032CosPowerTimesPowerOfLinearInSinClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, g, m, p}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[m, p, 1], 0]}
result:     Multiply[g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[-1, Add[a, Multiply[-1, b]], Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Add[a, b], Add[1, Sin[Add[e, Multiply[f, x]]]]], -1]], Multiply[m, Power[2, -1]]], Power[Multiply[f, Add[a, b], Add[m, 1]], -1], Hypergeometric2F1[Add[m, 1], Add[Multiply[m, Power[2, -1]], 1], Add[m, 2], Multiply[2, Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Add[a, b], Add[1, Sin[Add[e, Multiply[f, x]]]]], -1]]]]
```
