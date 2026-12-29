# Chapter04.Section04_01_02_02.ProofsRules019To022OfCosPower: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsRules019To022OfCosPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.2.2 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule020CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[f, 0]`; `NeQ[Add[Add[Multiply[2, m], p], 1], 0]`; `EqQ[Multiply[m, Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`; `EqQ[Multiply[n, Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`; `EqQ[Multiply[n, Add[Multiply[b, c], Multiply[a, d]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.2 #49, `OSR.Rubi.rubi04_01_02_02Rule049CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules049To050OfSinPowerAndPowerOfLinearInSin` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LtQ[m, -1], NeQ[Add[Multiply[2, m], p, 1], 0], Not[LtQ[m, n, -1]], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Multiply[b, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, 1]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Multiply[a, f, g, Add[Multiply[2, m], p, 1]], -1]], Star[Multiply[Add[m, n, p, 1], Power[Multiply[a, Add[Multiply[2, m], p, 1]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], p], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n]], x]]]
```
