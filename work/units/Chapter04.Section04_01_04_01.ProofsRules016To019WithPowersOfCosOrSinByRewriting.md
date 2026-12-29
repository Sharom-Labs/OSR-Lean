# Chapter04.Section04_01_04_01.ProofsRules016To019WithPowersOfCosOrSinByRewriting: 4.1.4.1 (a+b sin)^m (A+B sin+C sin^2)

File: `OSR/Rubi/Chapter04/Section04_01_04_01/ProofsRules016To019WithPowersOfCosOrSinByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.1.4.1 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_04_01Rule018SinPowerTimesQuadraticBinomialInSinRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #5, `OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRules004To005OfSinPowerAndQuadraticBinomialInSin` (similarity 0.73).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs b ≠ 0 as well; integration.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], p_]], m_], Add[A., Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, e, f, A, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], p]], m], Power[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[m, p]], -1]], Int[Multiply[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[C, Power[Sin[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.1.4.1 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_04_01Rule016SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #15, `OSR.Rubi.rubi04_01_04_01Rule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[b., Power[sin[Add[e., Multiply[f., x_]]], p_]], m_], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, e, f, A, B, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[b, Power[Sin[Add[e, Multiply[f, x]]], p]], m], Power[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[m, p]], -1]], Int[Multiply[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[B, Sin[Add[e, Multiply[f, x]]]], Multiply[C, Power[Sin[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.1.4.1 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_04_01Rule019CosPowerTimesQuadraticBinomialInCosRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #5, `OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRules004To005OfSinPowerAndQuadraticBinomialInSin` (similarity 0.64).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs b ≠ 0 as well; integration.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Multiply[b., Power[cos[Add[e., Multiply[f., x_]]], p_]], m_], Add[A., Multiply[C., Power[cos[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, e, f, A, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[b, Power[Cos[Add[e, Multiply[f, x]]], p]], m], Power[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[m, p]], -1]], Int[Multiply[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[C, Power[Cos[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.1.4.1 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_04_01Rule017CosPowerTimesQuadraticInCosRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], GtQ[b, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #15, `OSR.Rubi.rubi04_01_04_01Rule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Multiply[b., Power[cos[Add[e., Multiply[f., x_]]], p_]], m_], Add[A., Multiply[B., cos[Add[e., Multiply[f., x_]]]], Multiply[C., Power[cos[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, e, f, A, B, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[b, Power[Cos[Add[e, Multiply[f, x]]], p]], m], Power[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[m, p]], -1]], Int[Multiply[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[B, Cos[Add[e, Multiply[f, x]]]], Multiply[C, Power[Cos[Add[e, Multiply[f, x]]], 2]]]], x]]
```
