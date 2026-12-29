# Chapter07.Section07_03_04.ProofsRules025To094OfPowerOfLinearInArccothBySubstitution: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules025To094OfPowerOfLinearInArccothBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 7.3.4 #94 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[-1, c, x, Sqrt[Add[1, Multiply[-1, 1, Power[Multiply[Power[c, 2], Power[x, 2]], -1]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sech[x]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #94 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p_], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[-1, c, x, Sqrt[Add[1, Multiply[-1, 1, Power[Multiply[Power[c, 2], Power[x, 2]], -1]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sech[x]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #44 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[Add[q, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #104, `OSR.Rubi.rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], ILtQ[Multiply[2, Add[q, 1]], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[Multiply[Power[c, 2], Power[x, 2]], Multiply[-1, 1]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Sinh[x], Multiply[2, Add[q, 1]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #44 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[Add[q, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #104, `OSR.Rubi.rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], ILtQ[Multiply[2, Add[q, 1]], 0], Not[IntegerQ[q]]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], Add[q, Multiply[1, Power[2, -1]]]], x, Sqrt[Multiply[Add[Multiply[Power[c, 2], Power[x, 2]], Multiply[-1, 1]], Power[Multiply[Power[c, 2], Power[x, 2]], -1]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Sinh[x], Multiply[2, Add[q, 1]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #26 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.7).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[-1, x, Sqrt[Add[1, Multiply[-1, 1, Power[Multiply[Power[c, 2], Power[x, 2]], -1]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csch[x]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.7).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[-1, x, Sqrt[Add[1, Multiply[-1, 1, Power[Multiply[Power[c, 2], Power[x, 2]], -1]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Csch[x]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #43 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.65).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], ILtQ[Multiply[2, Add[q, 1]], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], q], Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Sinh[x], Multiply[2, Add[q, 1]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #43 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[q]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.65).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], ILtQ[Multiply[2, Add[q, 1]], 0], IntegerQ[q]}
result:     Star[Multiply[-1, Power[Multiply[-1, d], q], Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Sinh[x], Multiply[2, Add[q, 1]]], -1]], x], x, Acoth[Multiply[c, x]]]]
```

### 7.3.4 #41 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #48, `OSR.Rubi.rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], ILtQ[Multiply[2, Add[q, 1]], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Cosh[x], Multiply[2, Add[q, 1]]], -1]], x], x, Atanh[Multiply[c, x]]]]
```

### 7.3.4 #41 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[q], GtQ[d, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #48, `OSR.Rubi.rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], ILtQ[Multiply[2, Add[q, 1]], 0], Or[IntegerQ[q], GtQ[d, 0]]}
result:     Star[Multiply[Power[d, q], Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Power[Power[Cosh[x], Multiply[2, Add[q, 1]]], -1]], x], x, Atanh[Multiply[c, x]]]]
```

### 7.3.4 #25 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #48, `OSR.Rubi.rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.51).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Multiply[c, Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sech[x]], x], x, Atanh[Multiply[c, x]]]]
```

### 7.3.4 #25 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #48, `OSR.Rubi.rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.51).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], GtQ[d, 0]}
result:     Star[Multiply[1, Power[Multiply[c, Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], p], Sech[x]], x], x, Atanh[Multiply[c, x]]]]
```
