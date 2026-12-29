# Chapter04.Section04_07_03.ProofsRules005To006OfFunctionAndCotPowerByRewriting: 4.7.3 Secant normalization rules

File: `OSR/Rubi/Chapter04/Section04_07_03/ProofsRules005To006OfFunctionAndCotPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.7.3 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], Not[IntegerQ[n]]]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.3 #7, `OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules007To008OfCscPowerAndSecPowerByReduction` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[d., sec[Add[a., Multiply[b., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], KnownSecantIntegrandQ[u, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[d, Sec[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Csc[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[d, Csc[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Sec[Add[a, Multiply[b, x]]]], Add[m, Multiply[-1, n]]], -1]], x]]
```

### 4.7.3 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `Or[IntegerQ[m], Not[IntegerQ[n]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.3 #7, `OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_03.ProofsRules007To008OfCscPowerAndSecPowerByReduction` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[d., csc[Add[a., Multiply[b., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], KnownSecantIntegrandQ[u, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[d, Sec[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Csc[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[d, Csc[Add[a, Multiply[b, x]]]], Add[m, n]], Power[Power[Multiply[d, Sec[Add[a, Multiply[b, x]]]], m], -1]], x]]
```
