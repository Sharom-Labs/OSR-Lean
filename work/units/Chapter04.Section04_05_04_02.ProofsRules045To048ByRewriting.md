# Chapter04.Section04_05_04_02.ProofsRules045To048ByRewriting: 4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2)

File: `OSR/Rubi/Chapter04/Section04_05_04_02/ProofsRules045To048ByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.5.4.2 #48 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.2 #6, `OSR.Rubi.rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], p_]], n_], Add[A., Multiply[C., Power[csc[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, C, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Multiply[n, p]], Add[A, Multiply[C, Power[Csc[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.5.4.2 #46 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.2 #11, `OSR.Rubi.rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., csc[Add[e., Multiply[f., x_]]]], p_]], n_], Add[A., Multiply[B., csc[Add[e., Multiply[f., x_]]]], Multiply[C., Power[csc[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Csc[Add[e, Multiply[f, x]]]], Multiply[n, p]], Add[A, Multiply[B, Csc[Add[e, Multiply[f, x]]]], Multiply[C, Power[Csc[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.5.4.2 #45 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.2 #11, `OSR.Rubi.rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction` (similarity 0.56).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sec[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], p_]], n_], Add[A., Multiply[B., sec[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sec[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sec[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[n, p]], Add[A, Multiply[B, Sec[Add[e, Multiply[f, x]]]], Multiply[C, Power[Sec[Add[e, Multiply[f, x]]], 2]]]], x]]
```

### 4.5.4.2 #47 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.4.2 #12, `OSR.Rubi.rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_04_02.ProofsRule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction` (similarity 0.55).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sec[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], p_]], n_], Add[A., Multiply[C., Power[sec[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, C, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sec[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[n, p]], Add[A, Multiply[C, Power[Sec[Add[e, Multiply[f, x]]], 2]]]], x]]
```
