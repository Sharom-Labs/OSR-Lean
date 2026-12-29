# Chapter07.Section07_01_04.ProofsRules001To024OfPowerOfLinearInArcsinhBySubstitution: 7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_04/ProofsRules001To024OfPowerOfLinearInArcsinhBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.1.4 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cosh[x], Sinh[x]], -1]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.4 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cosh[x], Sinh[x]], -1]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.4 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #28, `OSR.Rubi.rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsQuotientBySquareRoot` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Sinh[x], m]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.4 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #28, `OSR.Rubi.rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsQuotientBySquareRoot` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Sinh[x], m]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.4 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Tanh[x]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.4 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Tanh[x]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.4 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asinh[Multiply[c, x]]]]]]
```

### 7.1.4 #24 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution`. Current proof: `OSR.Rubi.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asinh[Multiply[c, x]]]]]]
```
