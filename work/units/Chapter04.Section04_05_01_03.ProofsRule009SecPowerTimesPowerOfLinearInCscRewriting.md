# Chapter04.Section04_05_01_03.ProofsRule009SecPowerTimesPowerOfLinearInCscRewriting: 4.5.1.3 (d sin)^n (a+b sec)^m

File: `OSR/Rubi/Chapter04/Section04_05_01_03/ProofsRule009SecPowerTimesPowerOfLinearInCscRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.5.1.3 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[p], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #16, `OSR.Rubi.rubi01_01_02_09Rule016LinearOverProductOfSqrtLinearAndQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsSubstitutions` (similarity 0.66).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., sec[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g, m, p}, x], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[g, IntPart[p]], Power[Multiply[g, Sec[Add[e, Multiply[f, x]]]], FracPart[p]], Power[Cos[Add[e, Multiply[f, x]]], FracPart[p]]], Int[Multiply[Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Power[Cos[Add[e, Multiply[f, x]]], p], -1]], x]]
```
