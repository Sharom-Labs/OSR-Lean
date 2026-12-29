# Chapter04.Section04_01_01_02.ProofsRules014To016OfCosPowerByReduction: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsRules014To016OfCosPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.1.2 #14 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[Add[Add[Multiply[2, m], p], 1], 0]`; `EqQ[Multiply[Add[p, -1], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (same family).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LeQ[m, -2], GtQ[p, 1], NeQ[Add[Multiply[2, m], p, 1], 0], Not[ILtQ[Add[m, p, 1], 0]], IntegersQ[Multiply[2, m], Multiply[2, p]]}
result:     Add[Multiply[2, g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, f, Add[Multiply[2, m], p, 1]], -1]], Star[Multiply[Power[g, 2], Add[p, Multiply[-1, 1]], Power[Multiply[Power[b, 2], Add[Multiply[2, m], p, 1]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]]], x]]]
```

### 4.1.1.2 #14 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule014CosPowerTimesPowerOfLinearInSinReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[Add[Add[Multiply[2, m], p], 1], 0]`; `EqQ[Multiply[Add[p, -1], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (same family).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LeQ[m, -2], GtQ[p, 1], NeQ[Add[Multiply[2, m], p, 1], 0], Not[ILtQ[Add[m, p, 1], 0]], IntegersQ[Multiply[2, m], Multiply[2, p]]}
result:     Add[Multiply[2, g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Multiply[b, f, Add[Multiply[2, m], p, 1]], -1]], Star[Multiply[Power[g, 2], Add[p, Multiply[-1, 1]], Power[Multiply[Power[b, 2], Add[Multiply[2, m], p, 1]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 2]]], x]]]
```
