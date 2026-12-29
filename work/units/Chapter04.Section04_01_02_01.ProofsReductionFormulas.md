# Chapter04.Section04_01_02_01.ProofsReductionFormulas: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsReductionFormulas.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.2.1 #7 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[Add[m, n], 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.1 #11, `OSR.Rubi.rubi04_01_02_01Rule011TwoPowersOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules010To013WithPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IGtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], Not[LtQ[n, -1]], Not[And[IGtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0], LtQ[n, m]]], Not[And[ILtQ[Add[m, n], 0], GtQ[Add[Multiply[2, m], n, 1], 0]]]}
result:     Add[Multiply[-1, b, Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Multiply[f, Add[m, n]], -1]], Star[Multiply[a, Add[Multiply[2, m], Multiply[-1, 1]], Power[Add[m, n], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n]], x]]]
```

### 4.1.2.1 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule007TwoPowersOfLinearInSinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[Add[m, n], 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.1 #28, `OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IGtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], Not[LtQ[n, -1]], Not[And[IGtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0], LtQ[n, m]]], Not[And[ILtQ[Add[m, n], 0], GtQ[Add[Multiply[2, m], n, 1], 0]]]}
result:     Add[Multiply[-1, b, Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Multiply[f, Add[m, n]], -1]], Star[Multiply[a, Add[Multiply[2, m], Multiply[-1, 1]], Power[Add[m, n], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[-1, 1]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n]], x]]]
```
