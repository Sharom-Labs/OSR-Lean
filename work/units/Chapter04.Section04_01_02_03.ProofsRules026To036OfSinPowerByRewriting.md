# Chapter04.Section04_01_02_03.ProofsRules026To036OfSinPowerByRewriting: 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_03/ProofsRules026To036OfSinPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.2.3 #32 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[n], Not[IntegerQ[p]]]`; `Or[IntegerQ[n], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.3 #13, `OSR.Rubi.rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules008To013WithPowersOfSinAndLinearInSinByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Multiply[g., sin[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[g, Sin[Add[e, Multiply[f, x]]]], n], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n], -1]], Int[Multiply[Power[Multiply[g, Sin[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, n]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], x]]
```
