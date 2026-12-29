# Chapter07.Section07_01_05.ProofsRules014To019OfPowerOfLinearInArcsinhAndLinearPower: 7.1.5 u (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_05/ProofsRules014To019OfPowerOfLinearInArcsinhAndLinearPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.1.5 #15 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.54).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 7.1.5 #19 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], IntegerQ[m], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 7.1.5 #17 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.48).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], GtQ[d, 0], LtQ[n, -1]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.5 #15 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_05Rule015LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.47).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 7.1.5 #19 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_05Rule019LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.46).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], IntegerQ[m], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 7.1.5 #14 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.43).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m_], Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], ILtQ[m, 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], m], Add[d, Multiply[e, Power[x, 2]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Add[Multiply[d, g, m], Multiply[2, e, f, x], Multiply[e, g, Add[m, 2], Power[x, 2]]], Power[Add[f, Multiply[g, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.5 #17 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_05Rule017LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.4).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[m, 0], GtQ[d, 0], LtQ[n, -1]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.5 #14 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.36).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m_], Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[e, Multiply[Power[c, 2], d]], ILtQ[m, 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], m], Add[d, Multiply[e, Power[x, 2]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Add[Multiply[d, g, m], Multiply[2, e, f, x], Multiply[e, g, Add[m, 2], Power[x, 2]]], Power[Add[f, Multiply[g, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```
