# Chapter07.Section07_02_03.ProofsRules008To013OfPowerOfLinearInArccoshByReduction: 7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_03/ProofsRules008To013OfPowerOfLinearInArccoshByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 7.2.3 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule010QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule010QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule010QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule010QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule011TwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule011TwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d1, d2, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule011TwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule011TwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d1, d2, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule008SqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule008SqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #91, `OSR.Rubi.rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsRelease` (similarity 0.71).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0]}
result:     Add[Multiply[x, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[2, -1]], Multiply[-1, Star[Multiply[b, c, n, Power[2, -1], Simp[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]], Multiply[-1, Star[Multiply[1, Power[2, -1], Simp[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]]]], Int[Multiply[Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]], x]]]]
```

### 7.2.3 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule008SqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule008SqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #91, `OSR.Rubi.rubi01_01_02_09Rule091LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsRelease` (similarity 0.71).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0]}
result:     Add[Multiply[x, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[2, -1]], Multiply[-1, Star[Multiply[b, c, n, Power[2, -1], Simp[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]], Multiply[-1, Star[Multiply[1, Power[2, -1], Simp[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]]]], Int[Multiply[Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]], x]]]]
```

### 7.2.3 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule012PowerOfLinearInArccoshOverQuadraticBinomialToThreeHalvesReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule012PowerOfLinearInArccoshOverQuadraticBinomialToThreeHalvesReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #23, `OSR.Rubi.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Star[Multiply[b, c, n, Power[d, -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.2.3 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule012PowerOfLinearInArccoshOverQuadraticBinomialToThreeHalvesReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule012PowerOfLinearInArccoshOverQuadraticBinomialToThreeHalvesReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #23, `OSR.Rubi.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Star[Multiply[b, c, n, Power[d, -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.2.3 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule009TwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule009TwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[d1, 0]`; `NeQ[d2, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #105, `OSR.Rubi.rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules096To105WithPowersOfLinearAndQuadraticBinomial` (similarity 0.7).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0]}
result:     Add[Multiply[x, Sqrt[Add[d1, Multiply[e1, x]]], Sqrt[Add[d2, Multiply[e2, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[2, -1]], Multiply[-1, Star[Multiply[b, c, n, Power[2, -1], Simp[Multiply[Sqrt[Add[d1, Multiply[e1, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Simp[Multiply[Sqrt[Add[d2, Multiply[e2, x]]], Power[Sqrt[Add[-1, Multiply[c, x]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]], Multiply[-1, Star[Multiply[1, Power[2, -1], Simp[Multiply[Sqrt[Add[d1, Multiply[e1, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Simp[Multiply[Sqrt[Add[d2, Multiply[e2, x]]], Power[Sqrt[Add[-1, Multiply[c, x]]], -1]]]], Int[Multiply[Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]], x]]]]
```

### 7.2.3 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule009TwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule009TwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[d1, 0]`; `NeQ[d2, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #105, `OSR.Rubi.rubi01_01_02_09Rule105LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules096To105WithPowersOfLinearAndQuadraticBinomial` (similarity 0.7).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0]}
result:     Add[Multiply[x, Sqrt[Add[d1, Multiply[e1, x]]], Sqrt[Add[d2, Multiply[e2, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[2, -1]], Multiply[-1, Star[Multiply[b, c, n, Power[2, -1], Simp[Multiply[Sqrt[Add[d1, Multiply[e1, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Simp[Multiply[Sqrt[Add[d2, Multiply[e2, x]]], Power[Sqrt[Add[-1, Multiply[c, x]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]], Multiply[-1, Star[Multiply[1, Power[2, -1], Simp[Multiply[Sqrt[Add[d1, Multiply[e1, x]]], Power[Sqrt[Add[1, Multiply[c, x]]], -1]]], Simp[Multiply[Sqrt[Add[d2, Multiply[e2, x]]], Power[Sqrt[Add[-1, Multiply[c, x]]], -1]]]], Int[Multiply[Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]]], -1]], x]]]]
```

### 7.2.3 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule013PowerOfLinearInArccoshOverTwoThreeHalvesPowersOfLinearReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule013PowerOfLinearInArccoshOverTwoThreeHalvesPowersOfLinearReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #89, `OSR.Rubi.rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.67).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[Power[Add[d1_, Multiply[e1., x_]], Multiply[3, Power[2, -1]]], Power[Add[d2_, Multiply[e2., x_]], Multiply[3, Power[2, -1]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d1, d2, Sqrt[Add[d1, Multiply[e1, x]]], Sqrt[Add[d2, Multiply[e2, x]]]], -1]], Star[Multiply[b, c, n, Power[Multiply[d1, d2], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Power[Sqrt[Add[d1, Multiply[e1, x]]], -1]]], Simp[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d2, Multiply[e2, x]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.2.3 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule013PowerOfLinearInArccoshOverTwoThreeHalvesPowersOfLinearReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule013PowerOfLinearInArccoshOverTwoThreeHalvesPowersOfLinearReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #89, `OSR.Rubi.rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.67).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[Power[Add[d1_, Multiply[e1., x_]], Multiply[3, Power[2, -1]]], Power[Add[d2_, Multiply[e2., x_]], Multiply[3, Power[2, -1]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d1, d2, Sqrt[Add[d1, Multiply[e1, x]]], Sqrt[Add[d2, Multiply[e2, x]]]], -1]], Star[Multiply[b, c, n, Power[Multiply[d1, d2], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Power[Sqrt[Add[d1, Multiply[e1, x]]], -1]]], Simp[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d2, Multiply[e2, x]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```
