# Chapter04.Section04_05_04_01.ProofsRules028To031ByRewriting: 4.5.4.1 (a+b sec)^m (A+B sec+C sec^2)

File: `OSR/Rubi/Chapter04/Section04_05_04_01/ProofsRules028To031ByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.5.4.1 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_01Rule031CscPowerTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[Not[IntegerQ[p]], GtQ[a, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.1 #11, `OSR.Rubi.rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules011To012WithPowersOfLinearInCsc` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[a., Power[Multiply[b., csc[Add[e., Multiply[f., x_]]]], p_]], m_], Add[A., Multiply[C., Power[csc[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, A, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[Multiply[a, Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], p]], FracPart[m]], Power[Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[m]]], -1]], Int[Multiply[Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[C, Power[Csc[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.5.4.1 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_01Rule029CscPowerTimesQuadraticInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[Not[IntegerQ[p]], GtQ[a, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.1 #14, `OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules013To014OfPowerOfLinearInCscByReduction` (similarity 0.64).

```
pattern:    Int[Multiply[Power[Multiply[a., Power[Multiply[b., csc[Add[e., Multiply[f., x_]]]], p_]], m_], Add[A., Multiply[B., csc[Add[e., Multiply[f., x_]]]], Multiply[C., Power[csc[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, A, B, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[Multiply[a, Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], p]], FracPart[m]], Power[Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[m]]], -1]], Int[Multiply[Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[B, Csc[Add[e, Multiply[f, x]]]], Multiply[C, Power[Csc[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.5.4.1 #30 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_01Rule030SecPowerTimesQuadraticBinomialInSecRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[Not[IntegerQ[p]], GtQ[a, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.1 #6, `OSR.Rubi.rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRule006CscPowerTimesQuadraticBinomialInCscReduction` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Multiply[a., Power[Multiply[b., sec[Add[e., Multiply[f., x_]]]], p_]], m_], Add[A., Multiply[C., Power[sec[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, A, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[Multiply[a, Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], p]], FracPart[m]], Power[Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[m]]], -1]], Int[Multiply[Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[C, Power[Sec[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.5.4.1 #28 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_01Rule028SecPowerTimesQuadraticInSecRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[m, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[m, p]], Or[Not[IntegerQ[p]], GtQ[a, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.1 #14, `OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_01.ProofsRules013To014OfPowerOfLinearInCscByReduction` (similarity 0.52).

```
pattern:    Int[Multiply[Power[Multiply[a., Power[Multiply[b., sec[Add[e., Multiply[f., x_]]]], p_]], m_], Add[A., Multiply[B., sec[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sec[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, A, B, C, m, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[Multiply[a, Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], p]], FracPart[m]], Power[Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[m]]], -1]], Int[Multiply[Power[Multiply[b, Sec[Add[e, Multiply[f, x]]]], Multiply[m, p]], Add[A, Multiply[B, Sec[Add[e, Multiply[f, x]]]], Multiply[C, Power[Sec[Add[e, Multiply[f, x]]], 2]]]], x]]
```
