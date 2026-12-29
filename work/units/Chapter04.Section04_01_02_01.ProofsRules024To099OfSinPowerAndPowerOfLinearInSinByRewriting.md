# Chapter04.Section04_01_02_01.ProofsRules024To099OfSinPowerAndPowerOfLinearInSinByRewriting: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules024To099OfSinPowerAndPowerOfLinearInSinByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.1.2.1 #53 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule053PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[n], GtQ[Multiply[b, d], 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #84, `OSR.Rubi.rubi04_01_02_01Rule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule084OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[m]], GtQ[a, 0], Not[GtQ[Multiply[d, Power[b, -1]], 0]]}
result:     Star[Multiply[Power[Multiply[d, Power[b, -1]], IntPart[n]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], FracPart[n]], Power[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], FracPart[n]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], n]], x]]
```

### 4.1.2.1 #54 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[a, 0]]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #26, `OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule026SinSquaredTimesPowerOfLinearInSinReduction` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, m, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[m]], Not[GtQ[a, 0]]}
result:     Star[Multiply[Power[a, IntPart[m]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], FracPart[m]], Power[Power[Add[1, Multiply[b, Power[a, -1], Sin[Add[e, Multiply[f, x]]]]], FracPart[m]], -1]], Int[Multiply[Power[Add[1, Multiply[b, Power[a, -1], Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n]], x]]
```

### 4.1.2.1 #98 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule098PowerOfLinearInSinTimesSinPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #26, `OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule026SinSquaredTimesPowerOfLinearInSinReduction` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], p_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```

### 4.1.2.1 #99 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule099PowerOfLinearInCosTimesCosPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[Multiply[n, p]], Or[IntegerQ[Multiply[Add[p, -1], Power[2, -1]]], Not[IntegerQ[p]]]]`; `Or[IntegerQ[Multiply[n, p]], Or[Not[IntegerQ[p]], GtQ[c, 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #26, `OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule026SinSquaredTimesPowerOfLinearInSinReduction` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., cos[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., cos[Add[e., Multiply[f., x_]]]], p_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Cos[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Cos[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Cos[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Cos[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```
