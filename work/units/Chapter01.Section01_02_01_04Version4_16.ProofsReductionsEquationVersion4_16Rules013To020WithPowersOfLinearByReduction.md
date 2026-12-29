# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsEquationVersion4_16Rules013To020WithPowersOfLinearByReduction: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsEquationVersion4_16Rules013To020WithPowersOfLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.1.4 #18 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule018TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule018TwoLinearPowersTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[Add[n, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (similarity 0.9).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], GtQ[p, 0], LtQ[n, -1], Not[And[IntegerQ[Add[n, p]], LeQ[Add[n, p, 2], 0]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[g, Add[n, 1]], -1]], Multiply[c, m, Power[Multiply[e, g, Add[n, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.4 #18 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule018TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule018TwoLinearPowersTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[Add[n, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (similarity 0.9).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], GtQ[p, 0], LtQ[n, -1], Not[And[IntegerQ[Add[n, p]], LeQ[Add[n, p, 2], 0]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[g, Add[n, 1]], -1]], Multiply[c, m, Power[Multiply[e, g, Add[n, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.4 #13 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule013LinearPowerTimesQuadraticBinomialPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule013LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_real`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #77, `OSR.Rubi.rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules075To077WithPowersOfLinearAndQuadraticBinomial` (similarity 0.77).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], ILtQ[n, 0], ILtQ[Add[n, Multiply[2, p]], 0], Not[IGtQ[n, 0]]}
result:     Add[Multiply[d, Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, a, p, Add[Multiply[e, f], Multiply[-1, d, g]], Add[d, Multiply[e, x]]], -1]], Multiply[1, Power[Multiply[p, 2, c, d, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[c, Power[x, 2]]], p], Add[Multiply[c, e, f, Add[Multiply[2, p], 1]], Multiply[-1, c, d, g, Add[n, Multiply[2, p], 1]], Multiply[c, e, g, Add[n, Multiply[2, p], 2], x]]], x]]]
```

### 1.2.1.4 #13 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule013LinearPowerTimesQuadraticBinomialPowerOverLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule013LinearPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #77, `OSR.Rubi.rubi01_02_01_04Version4_16Rule077LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules075To077WithPowersOfLinearAndQuadraticBinomial` (similarity 0.77).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], ILtQ[n, 0], ILtQ[Add[n, Multiply[2, p]], 0], Not[IGtQ[n, 0]]}
result:     Add[Multiply[d, Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, a, p, Add[Multiply[e, f], Multiply[-1, d, g]], Add[d, Multiply[e, x]]], -1]], Multiply[1, Power[Multiply[p, 2, c, d, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[c, Power[x, 2]]], p], Add[Multiply[c, e, f, Add[Multiply[2, p], 1]], Multiply[-1, c, d, g, Add[n, Multiply[2, p], 1]], Multiply[c, e, g, Add[n, Multiply[2, p], 2], x]]], x]]]
```

### 1.2.1.4 #20 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule020TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule020TwoLinearPowersTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[Add[m, Multiply[-1, n], -1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], GtQ[p, 0], NeQ[Add[m, Multiply[-1, n], Multiply[-1, 1]], 0], Not[IGtQ[n, 0]], Not[And[IntegerQ[Add[n, p]], LtQ[Add[n, p, 2], 0]]], RationalQ[n]}
result:     Add[Multiply[-1, Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[g, Add[m, Multiply[-1, n], Multiply[-1, 1]]], -1]], Multiply[-1, m, Add[Multiply[c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g]], Power[Multiply[Power[e, 2], g, Add[m, Multiply[-1, n], Multiply[-1, 1]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.4 #20 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule020TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule020TwoLinearPowersTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, p], 0]`; `NeQ[Add[m, Multiply[-1, n], -1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], EqQ[Add[m, p], 0], GtQ[p, 0], NeQ[Add[m, Multiply[-1, n], Multiply[-1, 1]], 0], Not[IGtQ[n, 0]], Not[And[IntegerQ[Add[n, p]], LtQ[Add[n, p, 2], 0]]], RationalQ[n]}
result:     Add[Multiply[-1, Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[g, Add[m, Multiply[-1, n], Multiply[-1, 1]]], -1]], Multiply[-1, m, Add[Multiply[c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g]], Power[Multiply[Power[e, 2], g, Add[m, Multiply[-1, n], Multiply[-1, 1]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```
