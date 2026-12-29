# Chapter04.Section04_05_02_01.ProofsRules002To005WithPowersOfLinearInCsc: 4.5.2.1 (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_01/ProofsRules002To005WithPowersOfLinearInCsc.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.5.2.1 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting`. Current proof: `OSR.Rubi.rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.2.1 #23, `OSR.Rubi.rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules022To025OfLinearInCscByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], RationalQ[n], Not[And[IntegerQ[n], GtQ[Add[m, Multiply[-1, n]], 0]]]}
result:     Star[Power[Multiply[-1, a, c], m], Int[Multiply[Power[Cot[Add[e, Multiply[f, x]]], Multiply[2, m]], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]]], x]]
```
