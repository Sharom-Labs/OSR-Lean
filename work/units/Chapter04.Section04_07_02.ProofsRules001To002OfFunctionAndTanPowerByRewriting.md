# Chapter04.Section04_07_02.ProofsRules001To002OfFunctionAndTanPowerByRewriting: 4.7.2 Tangent normalization rules

File: `OSR/Rubi/Chapter04/Section04_07_02/ProofsRules001To002OfFunctionAndTanPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.7.2 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], Not[IntegerQ[n]]]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #62, `OSR.Rubi.rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., tan[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[d., cos[Add[a., Multiply[b., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], KnownCotangentIntegrandQ[u, x]}
result:     Star[Multiply[Power[Multiply[c, Tan[Add[a, Multiply[b, x]]]], m], Power[Multiply[d, Cos[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Sin[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[d, Sin[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Cos[Add[a, Multiply[b, x]]]], Add[m, Multiply[-1, n]]], -1]], x]]
```

### 4.7.2 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[Multiply[c, d], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Rule057OneOverProductOfSqrtLinearAndQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[d., tan[Add[a., Multiply[b., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], KnownTangentIntegrandQ[u, x]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[d, Tan[Add[a, Multiply[b, x]]]], m]], Int[Multiply[ActivateTrig[u], Power[Multiply[d, Tan[Add[a, Multiply[b, x]]]], Add[n, Multiply[-1, m]]]], x]]
```
