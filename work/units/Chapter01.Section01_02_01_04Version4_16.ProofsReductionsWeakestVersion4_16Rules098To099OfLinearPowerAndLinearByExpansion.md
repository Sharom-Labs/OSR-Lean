# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules098To099OfLinearPowerAndLinearByExpansion: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules098To099OfLinearPowerAndLinearByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.4 #98 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #70, `OSR.Rubi.rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction` (similarity 0.82).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], GtQ[p, 0], LtQ[n, -1]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Add[Multiply[c, d, f], Multiply[-1, b, e, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.4 #98 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule098LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #70, `OSR.Rubi.rubi01_02_01_04Version4_16Rule070LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction` (similarity 0.82).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], GtQ[p, 0], LtQ[n, -1]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Add[Multiply[c, d, f], Multiply[-1, b, e, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.4 #99 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #73, `OSR.Rubi.rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction` (similarity 0.79).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], GtQ[p, 0], LtQ[n, -1]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Add[Multiply[c, d, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.4 #99 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule099LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #73, `OSR.Rubi.rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction` (similarity 0.79).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], GtQ[p, 0], LtQ[n, -1]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], n], Add[Multiply[c, d, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```
