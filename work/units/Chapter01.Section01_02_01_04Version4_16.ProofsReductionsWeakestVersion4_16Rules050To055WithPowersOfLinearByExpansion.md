# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules050To055WithPowersOfLinearByExpansion: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules050To055WithPowersOfLinearByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.4 #50 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_real`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #73, `OSR.Rubi.rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction` (similarity 0.8).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Multiply[Add[d., Multiply[e., x_]], Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], FractionQ[p], GtQ[p, 0]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Simp[Add[Multiply[c, d, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], x], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], -1]], x]]]
```

### 1.2.1.4 #50 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule050QuadraticBinomialPowerOverTwoLinearsExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #73, `OSR.Rubi.rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction` (similarity 0.8).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Multiply[Add[d., Multiply[e., x_]], Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], FractionQ[p], GtQ[p, 0]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[-1, 1, Power[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]]], -1], Int[Multiply[Simp[Add[Multiply[c, d, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], x], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], -1]], x]]]
```

### 1.2.1.4 #55 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_real`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #83, `OSR.Rubi.rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsRootQuotient` (similarity 0.78).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]], GtQ[m, 0], GtQ[n, 1]}
result:     Add[Multiply[g, Power[Power[c, 2], -1], Int[Multiply[Simp[Add[Multiply[2, c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g], Multiply[c, e, g, x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]]], x]], Multiply[1, Power[Power[c, 2], -1], Int[Multiply[Simp[Add[Multiply[Power[c, 2], d, Power[f, 2]], Multiply[-1, 2, a, c, e, f, g], Multiply[-1, a, c, d, Power[g, 2]], Multiply[a, b, e, Power[g, 2]], Multiply[Add[Multiply[Power[c, 2], e, Power[f, 2]], Multiply[2, Power[c, 2], d, f, g], Multiply[-1, 2, b, c, e, f, g], Multiply[-1, b, c, d, Power[g, 2]], Multiply[Power[b, 2], e, Power[g, 2]], Multiply[-1, a, c, e, Power[g, 2]]], x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.4 #55 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule055TwoLinearPowersOverQuadraticExpansion_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]], GtQ[m, 0], GtQ[n, 1]}
result:     Add[Multiply[g, Power[Power[c, 2], -1], Int[Multiply[Simp[Add[Multiply[2, c, e, f], Multiply[c, d, g], Multiply[-1, b, e, g], Multiply[c, e, g, x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]]], x]], Multiply[1, Power[Power[c, 2], -1], Int[Multiply[Simp[Add[Multiply[Power[c, 2], d, Power[f, 2]], Multiply[-1, 2, a, c, e, f, g], Multiply[-1, a, c, d, Power[g, 2]], Multiply[a, b, e, Power[g, 2]], Multiply[Add[Multiply[Power[c, 2], e, Power[f, 2]], Multiply[2, Power[c, 2], d, f, g], Multiply[-1, 2, b, c, e, f, g], Multiply[-1, b, c, d, Power[g, 2]], Multiply[Power[b, 2], e, Power[g, 2]], Multiply[-1, a, c, e, Power[g, 2]]], x]], x], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```
