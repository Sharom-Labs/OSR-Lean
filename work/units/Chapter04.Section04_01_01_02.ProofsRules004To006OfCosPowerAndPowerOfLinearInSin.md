# Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsRules004To006OfCosPowerAndPowerOfLinearInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.1.2 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingWithIntegralBinomialOrder`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingWithIntegralBinomialOrder_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.1.2 #5, `OSR.Rubi.rubi04_01_01_02Rule005CosPowerTimesPowerOfLinearInSinClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], LtQ[p, -1], GeQ[Add[Multiply[2, m], p], 0]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```

### 4.1.1.2 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingWithIntegralBinomialOrder`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule004CosPowerTimesPowerOfLinearInSinRewritingWithIntegralBinomialOrder_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.1.2 #5, `OSR.Rubi.rubi04_01_01_02Rule005CosPowerTimesPowerOfLinearInSinClosedForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], LtQ[p, -1], GeQ[Add[Multiply[2, m], p], 0]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```
