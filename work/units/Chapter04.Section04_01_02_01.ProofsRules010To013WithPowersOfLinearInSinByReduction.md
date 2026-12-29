# Chapter04.Section04_01_02_01.ProofsRules010To013WithPowersOfLinearInSinByReduction: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules010To013WithPowersOfLinearInSinByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.2.1 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule011TwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule011TwoPowersOfLinearInSinReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[f, 0]`; `NeQ[Add[Multiply[2, m], 1], 0]`; `EqQ[Multiply[m, Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`; `EqQ[Multiply[n, Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`; `EqQ[Multiply[n, Add[Multiply[b, c], Multiply[a, d]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #28, `OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction` (similarity 0.85).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], LtQ[m, -1], Not[LtQ[m, n, -1]], IntegersQ[Multiply[2, m], Multiply[2, n]]}
result:     Add[Multiply[b, Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Multiply[a, f, Add[Multiply[2, m], 1]], -1]], Star[Multiply[Add[m, n, 1], Power[Multiply[a, Add[Multiply[2, m], 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n]], x]]]
```
