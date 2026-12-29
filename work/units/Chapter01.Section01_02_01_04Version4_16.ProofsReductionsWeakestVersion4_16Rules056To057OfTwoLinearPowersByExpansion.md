# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules056To057OfTwoLinearPowersByExpansion: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules056To057OfTwoLinearPowersByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.4 #56 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_real`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]], GtQ[m, 0], GtQ[n, 1]}
result:     Add[Multiply[g, Power[c, -1], Int[Multiply[Simp[Add[Multiply[2, e, f], Multiply[d, g], Multiply[e, g, x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]]], x]], Multiply[1, Power[c, -1], Int[Multiply[Simp[Add[Multiply[c, d, Power[f, 2]], Multiply[-1, 2, a, e, f, g], Multiply[-1, a, d, Power[g, 2]], Multiply[Add[Multiply[c, e, Power[f, 2]], Multiply[2, c, d, f, g], Multiply[-1, a, e, Power[g, 2]]], x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.4 #56 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule056TwoLinearPowersOverQuadraticBinomialExpansion_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]], GtQ[m, 0], GtQ[n, 1]}
result:     Add[Multiply[g, Power[c, -1], Int[Multiply[Simp[Add[Multiply[2, e, f], Multiply[d, g], Multiply[e, g, x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]]], x]], Multiply[1, Power[c, -1], Int[Multiply[Simp[Add[Multiply[c, d, Power[f, 2]], Multiply[-1, 2, a, e, f, g], Multiply[-1, a, d, Power[g, 2]], Multiply[Add[Multiply[c, e, Power[f, 2]], Multiply[2, c, d, f, g], Multiply[-1, a, e, Power[g, 2]]], x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.4 #57 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_real`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #68, `OSR.Rubi.rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules068To069OfLinearPowerAndSqrtLinearByReduction` (similarity 0.76).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]], GtQ[m, 0], GtQ[n, 0]}
result:     Add[Multiply[e, g, Power[c, -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]]], x]], Multiply[1, Power[c, -1], Int[Multiply[Simp[Add[Multiply[c, d, f], Multiply[-1, a, e, g], Multiply[Add[Multiply[c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g]], x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.4 #57 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule057TwoLinearPowersOverQuadraticExpansion_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #68, `OSR.Rubi.rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules068To069OfLinearPowerAndSqrtLinearByReduction` (similarity 0.76).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]], GtQ[m, 0], GtQ[n, 0]}
result:     Add[Multiply[e, g, Power[c, -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]]], x]], Multiply[1, Power[c, -1], Int[Multiply[Simp[Add[Multiply[c, d, f], Multiply[-1, a, e, g], Multiply[Add[Multiply[c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g]], x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```
