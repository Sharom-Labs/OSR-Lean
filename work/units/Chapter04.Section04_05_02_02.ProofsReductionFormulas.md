# Chapter04.Section04_05_02_02.ProofsReductionFormulas: 4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_02/ProofsReductionFormulas.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.5.2.2 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction`. Current proof: `OSR.Rubi.rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[Add[Multiply[2, m], 1], 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.5.2.2 #36, `OSR.Rubi.rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules030To037WithPowersOfCscAndLinearInCsc` (similarity 0.58).

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[And[ILtQ[m, 0], ILtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0]], And[And[ILtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], ILtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0]], LtQ[m, n]]]}
result:     Add[Multiply[b, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[a, f, Add[Multiply[2, m], 1]], -1]], Star[Multiply[Add[m, n, 1], Power[Multiply[a, Add[Multiply[2, m], 1]], -1]], Int[Multiply[Csc[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n]], x]]]
```

### 4.5.2.2 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction`. Current proof: `OSR.Rubi.rubi04_05_02_02Rule011CscTimesTwoPowersOfLinearInCscReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[Add[Multiply[2, m], 1], 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.5.2.2 #36, `OSR.Rubi.rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules030To037WithPowersOfCscAndLinearInCsc` (similarity 0.58).

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[And[ILtQ[m, 0], ILtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0]], And[And[ILtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], ILtQ[Add[n, Multiply[-1, 1, Power[2, -1]]], 0]], LtQ[m, n]]]}
result:     Add[Multiply[b, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[a, f, Add[Multiply[2, m], 1]], -1]], Star[Multiply[Add[m, n, 1], Power[Multiply[a, Add[Multiply[2, m], 1]], -1]], Int[Multiply[Csc[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], Add[m, 1]], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n]], x]]]
```
