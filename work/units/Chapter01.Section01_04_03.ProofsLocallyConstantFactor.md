# Chapter01.Section01_04_03.ProofsLocallyConstantFactor: 1.4.3 Miscellaneous algebraic functions

File: `OSR/Rubi/Chapter01/Section01_04_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

5 open tasks, easiest first.
### 1.4.3 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting`. Current proof: `OSR.Rubi.rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_complex`.
- Review: `EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0]`; `EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0]`; `EqQ[Add[Multiply[c, h], Multiply[-1, b, i]], 0]`; `IntegerQ[Add[m, Multiply[Multiply[-1, 1], Power[2, -1]]]]`; `Defined[Log[Multiply[i, Power[c, -1]]]]`; `NeQ[Multiply[i, Power[c, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #46, `OSR.Rubi.rubi01_04_03Rule046QuadraticOverProductOfQuadraticAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_], Multiply[i., Power[x_, 2]]], m.], Power[Add[d., Multiply[e., x_], Multiply[f., Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, n}, x], EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0], EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0], EqQ[Add[Multiply[c, h], Multiply[-1, b, i]], 0], IGtQ[Add[m, Multiply[1, Power[2, -1]]], 0], Not[GtQ[Multiply[i, Power[c, -1]], 0]]}
result:     Star[Multiply[Power[Multiply[i, Power[c, -1]], Add[m, Multiply[-1, 1, Power[2, -1]]]], Sqrt[Add[g, Multiply[h, x], Multiply[i, Power[x, 2]]]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], m], Power[Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]]], n]], x]]
```

### 1.4.3 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting`. Current proof: `OSR.Rubi.rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting_holds_complex`.
- Review: `EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0]`; `EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0]`; `EqQ[Add[Multiply[c, h], Multiply[-1, b, i]], 0]`; `IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]`; `Defined[Log[Multiply[i, Power[c, -1]]]]`; `NeQ[Multiply[i, Power[c, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #46, `OSR.Rubi.rubi01_04_03Rule046QuadraticOverProductOfQuadraticAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_], Multiply[i., Power[x_, 2]]], m.], Power[Add[d., Multiply[e., x_], Multiply[f., Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, n}, x], EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0], EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0], EqQ[Add[Multiply[c, h], Multiply[-1, b, i]], 0], ILtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], Not[GtQ[Multiply[i, Power[c, -1]], 0]]}
result:     Star[Multiply[Power[Multiply[i, Power[c, -1]], Add[m, Multiply[1, Power[2, -1]]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Sqrt[Add[g, Multiply[h, x], Multiply[i, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], m], Power[Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]]], n]], x]]
```

### 1.4.3 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0]`; `EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0]`; `IntegerQ[Add[m, Multiply[Multiply[-1, 1], Power[2, -1]]]]`; `Defined[Log[Multiply[i, Power[c, -1]]]]`; `NeQ[Multiply[i, Power[c, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #47, `OSR.Rubi.rubi01_04_03Rule047QuadraticOverProductOfQuadraticBinomialAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[g_, Multiply[i., Power[x_, 2]]], m.], Power[Add[d., Multiply[e., x_], Multiply[f., Sqrt[Add[a_, Multiply[c., Power[x_, 2]]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, i, n}, x], EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0], EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0], IGtQ[Add[m, Multiply[1, Power[2, -1]]], 0], Not[GtQ[Multiply[i, Power[c, -1]], 0]]}
result:     Star[Multiply[Power[Multiply[i, Power[c, -1]], Add[m, Multiply[-1, 1, Power[2, -1]]]], Sqrt[Add[g, Multiply[i, Power[x, 2]]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[c, Power[x, 2]]], m], Power[Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, Multiply[c, Power[x, 2]]]]]], n]], x]]
```

### 1.4.3 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0]`; `EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0]`; `IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]`; `Defined[Log[Multiply[i, Power[c, -1]]]]`; `NeQ[Multiply[i, Power[c, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #47, `OSR.Rubi.rubi01_04_03Rule047QuadraticOverProductOfQuadraticBinomialAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[g_, Multiply[i., Power[x_, 2]]], m.], Power[Add[d., Multiply[e., x_], Multiply[f., Sqrt[Add[a_, Multiply[c., Power[x_, 2]]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, i, n}, x], EqQ[Add[Power[e, 2], Multiply[-1, c, Power[f, 2]]], 0], EqQ[Add[Multiply[c, g], Multiply[-1, a, i]], 0], ILtQ[Add[m, Multiply[-1, 1, Power[2, -1]]], 0], Not[GtQ[Multiply[i, Power[c, -1]], 0]]}
result:     Star[Multiply[Power[Multiply[i, Power[c, -1]], Add[m, Multiply[1, Power[2, -1]]]], Sqrt[Add[a, Multiply[c, Power[x, 2]]]], Power[Sqrt[Add[g, Multiply[i, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[c, Power[x, 2]]], m], Power[Add[d, Multiply[e, x], Multiply[f, Sqrt[Add[a, Multiply[c, Power[x, 2]]]]]], n]], x]]
```

### 1.4.3 #61 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_04_03Rule061XPowerTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `Or[IntegerQ[q], GtQ[c, 0]]`; `NeQ[e, 0]`; `NeQ[d, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #28, `OSR.Rubi.rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsQuotientBySquareRoot` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[c_, Multiply[d., Power[x_, n.]]], q_], Power[Add[a_, Multiply[b., Power[x_, nn.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, nn, p}, x], Not[IntegerQ[p]], ILtQ[q, 0], IGtQ[Log[2, Multiply[nn, Power[n, -1]]], 0]}
result:     Star[Multiply[Power[Multiply[e, x], m], Power[Power[x, m], -1]], Int[Multiply[Power[x, m], ExpandToSum[Power[Add[c, Multiply[-1, d, Power[x, n]]], Multiply[-1, q]], x], Power[Add[a, Multiply[b, Power[x, nn]]], p], Power[Power[Add[Power[c, 2], Multiply[-1, Power[d, 2], Power[x, Multiply[2, n]]]], Multiply[-1, q]], -1]], x]]
```
