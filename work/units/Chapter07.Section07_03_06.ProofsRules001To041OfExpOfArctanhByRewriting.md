# Chapter07.Section07_03_06.ProofsRules001To041OfExpOfArctanhByRewriting: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRules001To041OfExpOfArctanhByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

24 open tasks, easiest first.
### 7.3.6 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]], IGtQ[Multiply[Add[n, 1], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], n]], x]]
```

### 7.3.6 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]], IGtQ[Multiply[Add[n, 1], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], n]], x]]
```

### 7.3.6 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], IntegerQ[p], ILtQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[Add[1, Multiply[-1, a, x]], n], -1]], x]]
```

### 7.3.6 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], IntegerQ[p], ILtQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[Add[1, Multiply[-1, a, x]], n], -1]], x]]
```

### 7.3.6 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], IntegerQ[p], IGtQ[Multiply[Add[n, 1], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], n]], x]]
```

### 7.3.6 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], IntegerQ[p], IGtQ[Multiply[Add[n, 1], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], n]], x]]
```

### 7.3.6 #28 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.75).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]], ILtQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[Add[1, Multiply[-1, a, x]], n], -1]], x]]
```

### 7.3.6 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.75).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]], ILtQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]], 0], Not[IntegerQ[Add[p, Multiply[-1, n, Power[2, -1]]]]]}
result:     Star[Power[c, p], Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[Add[1, Multiply[-1, a, x]], n], -1]], x]]
```

### 7.3.6 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, m, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]}
result:     Int[Multiply[Power[Multiply[c, x], m], Power[Add[1, Multiply[a, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.6 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, m, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]}
result:     Int[Multiply[Power[Multiply[c, x], m], Power[Add[1, Multiply[a, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.6 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Power[c, p], Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Power[c, p], Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Power[c, p], Int[Multiply[Power[Add[1, Multiply[-1, a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Power[c, p], Int[Multiply[Power[Add[1, Multiply[-1, a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #33 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[u_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Power[c, p], Int[Multiply[u, Power[Add[1, Multiply[-1, a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[u_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Power[c, p], Int[Multiply[u, Power[Add[1, Multiply[-1, a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Int[Multiply[Power[Multiply[c, x], m], Power[Add[1, Multiply[a, x]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]]]], -1]], x]
```

### 7.3.6 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Int[Multiply[Power[Multiply[c, x], m], Power[Add[1, Multiply[a, x]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]]]], -1]], x]
```

### 7.3.6 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule003ExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule003ExpOfArctanhRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.63).

```
pattern:    Int[Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]}
result:     Int[Multiply[Power[Add[1, Multiply[a, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.6 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule003ExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule003ExpOfArctanhRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.63).

```
pattern:    Int[Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]}
result:     Int[Multiply[Power[Add[1, Multiply[a, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.6 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule001ExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule001ExpOfArctanhRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.6).

```
pattern:    Int[Power[E, Multiply[n., Atanh[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[a, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Int[Multiply[Power[Add[1, Multiply[a, x]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]]]], -1]], x]
```

### 7.3.6 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule001ExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule001ExpOfArctanhRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.6).

```
pattern:    Int[Power[E, Multiply[n., Atanh[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[a, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Int[Multiply[Power[Add[1, Multiply[a, x]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]]]], -1]], x]
```

### 7.3.6 #41 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.55).

```
pattern:    Int[Power[E, Multiply[n., Atanh[Multiply[c., Add[a_, Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x]}
result:     Int[Multiply[Power[Add[1, Multiply[a, c], Multiply[b, c, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, c], Multiply[-1, b, c, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.6 #41 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.55).

```
pattern:    Int[Power[E, Multiply[n., Atanh[Multiply[c., Add[a_, Multiply[b., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x]}
result:     Int[Multiply[Power[Add[1, Multiply[a, c], Multiply[b, c, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, c], Multiply[-1, b, c, x]], Multiply[n, Power[2, -1]]], -1]], x]
```
