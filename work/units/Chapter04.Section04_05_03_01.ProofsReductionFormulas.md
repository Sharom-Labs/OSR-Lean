# Chapter04.Section04_05_03_01.ProofsReductionFormulas: 4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec)

File: `OSR/Rubi/Chapter04/Section04_05_03_01/ProofsReductionFormulas.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.5.3.1 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_03_01Rule016PowerOfLinearInCscTimesCscPowerTimesLinearInCscClosedForm`. Current proof: `OSR.Rubi.rubi04_05_03_01Rule016PowerOfLinearInCscTimesCscPowerTimesLinearInCscClosedForm_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `EqQ[Add[m, n, 1], 0]`; `EqQ[Add[Multiply[a, A, m], Multiply[-1, b, B, n]], 0]`; `NeQ[n, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.5.3.1 #6, `OSR.Rubi.rubi04_05_03_01Rule006CscTimesPowerOfLinearInCscTimesLinearInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules005To006OfCscAndPowerOfLinearInCscAndLinearInCscByReduction` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n_], Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, A, B, m, n}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[m, n, 1], 0], EqQ[Add[Multiply[a, A, m], Multiply[-1, b, B, n]], 0]}
result:     Multiply[A, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], n], Power[Multiply[f, n], -1]]
```

### 4.5.3.1 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_03_01Rule016PowerOfLinearInCscTimesCscPowerTimesLinearInCscClosedForm`. Current proof: `OSR.Rubi.rubi04_05_03_01Rule016PowerOfLinearInCscTimesCscPowerTimesLinearInCscClosedForm_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `EqQ[Add[m, n, 1], 0]`; `EqQ[Add[Multiply[a, A, m], Multiply[-1, b, B, n]], 0]`; `NeQ[n, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.5.3.1 #6, `OSR.Rubi.rubi04_05_03_01Rule006CscTimesPowerOfLinearInCscTimesLinearInCscReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules005To006OfCscAndPowerOfLinearInCscAndLinearInCscByReduction` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], n_], Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, A, B, m, n}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[m, n, 1], 0], EqQ[Add[Multiply[a, A, m], Multiply[-1, b, B, n]], 0]}
result:     Multiply[A, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], n], Power[Multiply[f, n], -1]]
```
