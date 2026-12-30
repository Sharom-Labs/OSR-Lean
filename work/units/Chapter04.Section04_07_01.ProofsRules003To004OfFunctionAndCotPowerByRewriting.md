# Chapter04.Section04_07_01.ProofsRules003To004OfFunctionAndCotPowerByRewriting: 4.7.1 Sine normalization rules

File: `OSR/Rubi/Chapter04/Section04_07_01/ProofsRules003To004OfFunctionAndCotPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.7.1 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], Not[IntegerQ[n]]]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #5, `OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRules004To005OfSinPowerAndQuadraticBinomialInSin` (similarity 0.68).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs b ≠ 0 as well; integration.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate states that.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[d., sin[Add[a., Multiply[b., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], KnownSineIntegrandQ[u, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[d, Sin[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Cos[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[d, Cos[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Sin[Add[a, Multiply[b, x]]]], Add[m, Multiply[-1, n]]], -1]], x]]
```

### 4.7.1 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `Or[IntegerQ[m], Not[IntegerQ[n]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #5, `OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRules004To005OfSinPowerAndQuadraticBinomialInSin` (similarity 0.66).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs b ≠ 0 as well; integration.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate states that.

```
pattern:    Int[Multiply[u_, Power[Multiply[c., cot[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[d., cos[Add[a., Multiply[b., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], KnownSineIntegrandQ[u, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[c, Cot[Add[a, Multiply[b, x]]]], m], Power[Multiply[d, Sin[Add[a, Multiply[b, x]]]], m], Power[Power[Multiply[d, Cos[Add[a, Multiply[b, x]]]], m], -1]], Int[Multiply[ActivateTrig[u], Power[Multiply[d, Cos[Add[a, Multiply[b, x]]]], Add[m, n]], Power[Power[Multiply[d, Sin[Add[a, Multiply[b, x]]]], m], -1]], x]]
```
