# Chapter04.Section04_01_02_01.ProofsRule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.2.1 #84 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_holds_complex`.
- Review: `GtQ[Multiply[d, Power[b, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.62).

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Sqrt[Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f}, x], LtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], GtQ[Power[b, 2], 0], Not[And[EqQ[Power[d, 2], 1], GtQ[Multiply[b, d], 0]]]}
result:     Star[Multiply[Sqrt[Multiply[Sign[b], Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Multiply[d, Sin[Add[e, Multiply[f, x]]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Multiply[Sign[b], Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```
