# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsEquationVersion4_16Rules003To012WithPowersOfLinear: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsEquationVersion4_16Rules003To012WithPowersOfLinear.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 1.2.1.4 #10 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #76, `OSR.Rubi.rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (similarity 0.82).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], IGtQ[n, 0], ILtQ[Add[n, Multiply[2, p]], 0]}
result:     Add[Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[e, p, Add[Power[b, 2], Multiply[-1, 4, a, c]], Add[d, Multiply[e, x]]], -1]], Multiply[-1, 1, Power[Multiply[d, e, p, Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Simp[Add[Multiply[b, Add[Multiply[a, e, g, n], Multiply[-1, c, d, f, Add[Multiply[2, p], 1]]]], Multiply[-1, 2, a, c, Add[Multiply[d, g, n], Multiply[-1, e, f, Add[Multiply[2, p], 1]]]], Multiply[-1, c, g, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Add[n, Multiply[2, p], 1], x]], x]], x]]]
```

### 1.2.1.4 #10 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule010LinearPowerTimesQuadraticPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #76, `OSR.Rubi.rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (similarity 0.82).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], IGtQ[n, 0], ILtQ[Add[n, Multiply[2, p]], 0]}
result:     Add[Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[e, p, Add[Power[b, 2], Multiply[-1, 4, a, c]], Add[d, Multiply[e, x]]], -1]], Multiply[-1, 1, Power[Multiply[d, e, p, Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Simp[Add[Multiply[b, Add[Multiply[a, e, g, n], Multiply[-1, c, d, f, Add[Multiply[2, p], 1]]]], Multiply[-1, 2, a, c, Add[Multiply[d, g, n], Multiply[-1, e, f, Add[Multiply[2, p], 1]]]], Multiply[-1, c, g, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Add[n, Multiply[2, p], 1], x]], x]], x]]]
```

### 1.2.1.4 #12 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_real`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #70, `OSR.Rubi.rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction` (similarity 0.79).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], ILtQ[n, 0], ILtQ[Add[n, Multiply[2, p]], 0], Not[IGtQ[n, 0]]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Multiply[p, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[Multiply[e, f], Multiply[-1, d, g]]], -1]], Multiply[1, Power[Multiply[p, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Add[Multiply[b, e, g, Add[n, p, 1]], Multiply[c, e, f, Add[Multiply[2, p], 1]], Multiply[-1, c, d, g, Add[n, Multiply[2, p], 1]], Multiply[c, e, g, Add[n, Multiply[2, p], 2], x]]], x]]]
```

### 1.2.1.4 #12 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule012LinearPowerTimesQuadraticPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #70, `OSR.Rubi.rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction` (similarity 0.79).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], ILtQ[n, 0], ILtQ[Add[n, Multiply[2, p]], 0], Not[IGtQ[n, 0]]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Multiply[p, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[Multiply[e, f], Multiply[-1, d, g]]], -1]], Multiply[1, Power[Multiply[p, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Add[Multiply[b, e, g, Add[n, p, 1]], Multiply[c, e, f, Add[Multiply[2, p], 1]], Multiply[-1, c, d, g, Add[n, Multiply[2, p], 1]], Multiply[c, e, g, Add[n, Multiply[2, p], 2], x]]], x]]]
```

### 1.2.1.4 #3 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `IntegerQ[p]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.79).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, n}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[p], Not[IGtQ[n, 0]]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[f, Multiply[g, x]], n], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```

### 1.2.1.4 #3 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `IntegerQ[p]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.79).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, n}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[p], Not[IGtQ[n, 0]]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[f, Multiply[g, x]], n], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```

### 1.2.1.4 #7 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `IntegerQ[m]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.79).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], ILtQ[m, 0], IntegerQ[n], Or[LtQ[n, 0], GtQ[p, 0]]}
result:     Int[Multiply[Power[Add[Multiply[a, Power[d, -1]], Multiply[c, x, Power[e, -1]]], Multiply[-1, m]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[m, p]]], x]
```

### 1.2.1.4 #7 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `IntegerQ[m]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.79).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], ILtQ[m, 0], IntegerQ[n], Or[LtQ[n, 0], GtQ[p, 0]]}
result:     Int[Multiply[Power[Add[Multiply[a, Power[d, -1]], Multiply[c, x, Power[e, -1]]], Multiply[-1, m]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[m, p]]], x]
```

### 1.2.1.4 #5 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.68).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, n.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Or[Or[Or[Not[IntegerQ[n]], Not[IntegerQ[Multiply[2, p]]]], IGtQ[n, 2]], And[GtQ[p, 0], NeQ[n, 2]]]}
result:     Int[Multiply[Power[x, n], Add[Multiply[a, Power[d, -1]], Multiply[c, x, Power[e, -1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]
```

### 1.2.1.4 #5 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule005XPowerTimesQuadraticPowerOverLinearRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.68).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, n.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Or[Or[Or[Not[IntegerQ[n]], Not[IntegerQ[Multiply[2, p]]]], IGtQ[n, 2]], And[GtQ[p, 0], NeQ[n, 2]]]}
result:     Int[Multiply[Power[x, n], Add[Multiply[a, Power[d, -1]], Multiply[c, x, Power[e, -1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]
```

### 1.2.1.4 #6 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.59).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, n.], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, n, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Or[Or[Or[Not[IntegerQ[n]], Not[IntegerQ[Multiply[2, p]]]], IGtQ[n, 2]], And[GtQ[p, 0], NeQ[n, 2]]]}
result:     Int[Multiply[Power[x, n], Add[Multiply[a, Power[d, -1]], Multiply[c, x, Power[e, -1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]
```

### 1.2.1.4 #6 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule006XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #39, `OSR.Rubi.rubi01_02_01_04Version4_16Rule039QuadraticHalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsQuadraticHalfShiftWithMagnitude` (similarity 0.59).
  Reason: At x = 0, a = −1, d = f = p = 1 and all other parameters zero, the integrand equals −1 over both fields. The old noninteger test excludes this point; simply deleting it leaves the square root of the negative quadratic binomial undefined. Shift the half power on the positive magnitude and retain the power of the sign or phase. No parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, n.], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, n, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Or[Or[Or[Not[IntegerQ[n]], Not[IntegerQ[Multiply[2, p]]]], IGtQ[n, 2]], And[GtQ[p, 0], NeQ[n, 2]]]}
result:     Int[Multiply[Power[x, n], Add[Multiply[a, Power[d, -1]], Multiply[c, x, Power[e, -1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]
```
