# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules039To049WithPowersOfLinear: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules039To049WithPowersOfLinear.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.4 #49 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_real`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #70, `OSR.Rubi.rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction` (similarity 0.8).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Multiply[Add[d., Multiply[e., x_]], Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], FractionQ[p], GtQ[p, 0]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Simp[Add[Multiply[c, d, f], Multiply[-1, b, e, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], -1]], x]]]
```

### 1.2.1.4 #49 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule049QuadraticPowerOverTwoLinearsExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #70, `OSR.Rubi.rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction` (similarity 0.8).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Multiply[Add[d., Multiply[e., x_]], Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], FractionQ[p], GtQ[p, 0]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Simp[Add[Multiply[c, d, f], Multiply[-1, b, e, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], -1]], x]]]
```

### 1.2.1.4 #39 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #61, `OSR.Rubi.rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsHalfShiftWithMagnitude` (similarity 0.75).
  Reason: At x = 0, d = −1, f = a = m = 1 and the remaining coefficients zero, the integrand has value −1 over both fields. The old exponent test excludes this point, and its residual square root of the powered affine base has no value. Shift the half power on the positive magnitude and keep the sign or phase power instead. There is no additional parameter condition.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], ILtQ[m, 0], ILtQ[n, 0], Not[IGtQ[n, 0]]}
result:     Int[ExpandIntegrand[Multiply[1, Power[Sqrt[Add[a, Multiply[c, Power[x, 2]]]], -1]], Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 1.2.1.4 #39 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule039TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #61, `OSR.Rubi.rubi01_02_01_04Version4_16Rule061HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsHalfShiftWithMagnitude` (similarity 0.75).
  Reason: At x = 0, d = −1, f = a = m = 1 and the remaining coefficients zero, the integrand has value −1 over both fields. The old exponent test excludes this point, and its residual square root of the powered affine base has no value. Shift the half power on the positive magnitude and keep the sign or phase power instead. There is no additional parameter condition.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IntegerQ[Add[p, Multiply[-1, 1, Power[2, -1]]]], ILtQ[m, 0], ILtQ[n, 0], Not[IGtQ[n, 0]]}
result:     Int[ExpandIntegrand[Multiply[1, Power[Sqrt[Add[a, Multiply[c, Power[x, 2]]]], -1]], Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```
