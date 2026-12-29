# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules100To101OfLinearPowerAndLinearByExpansion: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules100To101OfLinearPowerAndLinearByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.4 #101 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], LtQ[p, -1], GtQ[n, 0]}
result:     Add[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]], Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Add[Multiply[c, d, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.4 #101 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule101LinearPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], LtQ[p, -1], GtQ[n, 0]}
result:     Add[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]], Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Add[Multiply[c, d, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.4 #100 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], LtQ[p, -1], GtQ[n, 0]}
result:     Add[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]], Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Add[Multiply[c, d, f], Multiply[-1, b, e, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.4 #100 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule100LinearPowerTimesQuadraticPowerOverLinearExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[n]], Not[IntegerQ[p]], LtQ[p, -1], GtQ[n, 0]}
result:     Add[Multiply[e, Add[Multiply[e, f], Multiply[-1, d, g]], Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Add[d, Multiply[e, x]], -1]], x]], Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[n, Multiply[-1, 1]]], Add[Multiply[c, d, f], Multiply[-1, b, e, f], Multiply[a, e, g], Multiply[-1, c, Add[Multiply[e, f], Multiply[-1, d, g]], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```
