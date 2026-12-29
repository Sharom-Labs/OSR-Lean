# Chapter04.Section04_01_04_02.ProofsRules041To042WithQuadraticBinomialInCosOrSinByRewriting: 4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2)

File: `OSR/Rubi/Chapter04/Section04_01_04_02/ProofsRules041To042WithQuadraticBinomialInCosOrSinByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.4.2 #41 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule041SinPowerTimesPowerOfLinearInSinTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.2 #24, `OSR.Rubi.rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], p_]], m_], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.], Add[A., Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, A, C, m, n, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], p]], m], Power[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[m, p]], -1]], Int[Multiply[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[m, p]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Add[A, Multiply[C, Power[Sin[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.1.4.2 #42 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule042CosPowerTimesPowerOfLinearInCosTimesQuadraticBinomialInCosRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.2 #24, `OSR.Rubi.rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers` (similarity 0.56).

```
pattern:    Int[Multiply[Power[Multiply[b., Power[cos[Add[e., Multiply[f., x_]]], p_]], m_], Power[Add[c., Multiply[d., cos[Add[e., Multiply[f., x_]]]]], n.], Add[A., Multiply[C., Power[cos[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, A, C, m, n, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[b, Power[Cos[Add[e, Multiply[f, x]]], p]], m], Power[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[m, p]], -1]], Int[Multiply[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[m, p]], Power[Add[c, Multiply[d, Cos[Add[e, Multiply[f, x]]]]], n], Add[A, Multiply[C, Power[Cos[Add[e, Multiply[f, x]]], 2]]]], x]]
```
