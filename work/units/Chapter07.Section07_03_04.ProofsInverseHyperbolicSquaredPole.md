# Chapter07.Section07_03_04.ProofsInverseHyperbolicSquaredPole: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsInverseHyperbolicSquaredPole.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.4 #74 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], -1]], Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Multiply[2, Power[c, 2], d, Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[-1, Star[Multiply[b, p, Power[Multiply[2, c], -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]]
```

### 7.3.4 #74 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], -1]], Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Multiply[2, Power[c, 2], d, Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[-1, Star[Multiply[b, p, Power[Multiply[2, c], -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]]
```

### 7.3.4 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[2, b, c, Power[d, 2], Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[2, d, Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[2, b, c, Power[d, 2], Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, c, p, Power[2, -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]]
```

### 7.3.4 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[2, b, c, Power[d, 2], Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[2, d, Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[2, b, c, Power[d, 2], Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, c, p, Power[2, -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]]
```

### 7.3.4 #70 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[Power[b, 2], Add[p, 1], Add[p, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p_], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[p, -1], NeQ[p, -2]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, c, d, Add[p, 1], Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 2]], Power[Multiply[Power[b, 2], e, Add[p, 1], Add[p, 2], Add[d, Multiply[e, Power[x, 2]]]], -1]], Star[Multiply[4, Power[Multiply[Power[b, 2], Add[p, 1], Add[p, 2]], -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 2]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]
```

### 7.3.4 #70 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[Power[b, 2], Add[p, 1], Add[p, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p_], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[p, -1], NeQ[p, -2]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, c, d, Add[p, 1], Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 2]], Power[Multiply[Power[b, 2], e, Add[p, 1], Add[p, 2], Add[d, Multiply[e, Power[x, 2]]]], -1]], Star[Multiply[4, Power[Multiply[Power[b, 2], Add[p, 1], Add[p, 2]], -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 2]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]
```

### 7.3.4 #73 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], -1]], Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[2, Power[c, 2], d, Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[-1, Star[Multiply[b, p, Power[Multiply[2, c], -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]]
```

### 7.3.4 #73 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], 2], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[2, b, Power[c, 3], Power[d, 2], Add[p, 1]], -1]], Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[2, Power[c, 2], d, Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[-1, Star[Multiply[b, p, Power[Multiply[2, c], -1]], Int[Multiply[x, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Power[Add[d, Multiply[e, Power[x, 2]]], 2], -1]], x]]]]
```
