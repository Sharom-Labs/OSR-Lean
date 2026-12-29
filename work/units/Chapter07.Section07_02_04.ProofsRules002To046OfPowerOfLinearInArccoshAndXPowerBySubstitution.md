# Chapter07.Section07_02_04.ProofsRules002To046OfPowerOfLinearInArccoshAndXPowerBySubstitution: 7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_04/ProofsRules002To046OfPowerOfLinearInArccoshAndXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 7.2.4 #39 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #23, `OSR.Rubi.rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsHalfShiftWithMagnitude` (similarity 0.74).
  Reason: At x = 0, d = −1, f = a = m = 1 and the remaining coefficients zero, the integrand has value −1 over both fields. The old exponent test excludes this point, and its residual square root of the powered affine base has no value. Shift the half power on the positive magnitude and keep the sign or phase power instead. There is no additional parameter condition.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Cosh[x], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #39 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #23, `OSR.Rubi.rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsHalfShiftWithMagnitude` (similarity 0.74).
  Reason: At x = 0, d = −1, f = a = m = 1 and the remaining coefficients zero, the integrand has value −1 over both fields. The old exponent test excludes this point, and its residual square root of the powered affine base has no value. Shift the half power on the positive magnitude and keep the sign or phase power instead. There is no additional parameter condition.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Cosh[x], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #45 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.4 #45 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.4 #40 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #109, `OSR.Rubi.rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Power[Sqrt[Add[d1, Multiply[e1, x]]], -1]]], Simp[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d2, Multiply[e2, x]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Cosh[x], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #40 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #109, `OSR.Rubi.rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Power[Sqrt[Add[d1, Multiply[e1, x]]], -1]]], Simp[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d2, Multiply[e2, x]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Cosh[x], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #46 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.2 #38, `OSR.Rubi.rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules035To038BySubstitution` (similarity 0.69).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, n}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], IGtQ[Add[p, Multiply[3, Power[2, -1]]], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.4 #46 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.69).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, n}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], IGtQ[Add[p, Multiply[3, Power[2, -1]]], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.4 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule005PowerOfLinearInArccoshOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule005PowerOfLinearInArccoshOverProductOfXAndQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cosh[x], Sinh[x]], -1]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule005PowerOfLinearInArccoshOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule005PowerOfLinearInArccoshOverProductOfXAndQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cosh[x], Sinh[x]], -1]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule002XTimesPowerOfLinearInArccoshOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule002XTimesPowerOfLinearInArccoshOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #16, `OSR.Rubi.rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm` (similarity 0.64).

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Coth[x]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.4 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule002XTimesPowerOfLinearInArccoshOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_04Rule002XTimesPowerOfLinearInArccoshOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #16, `OSR.Rubi.rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm` (similarity 0.64).

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Coth[x]], x], x, Acosh[Multiply[c, x]]]]
```
