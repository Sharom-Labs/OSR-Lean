# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules096To097OfTwoLinearPowersByReduction: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules096To097OfTwoLinearPowersByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.1.4 #97 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `IntegerQ[p]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 0], NeQ[Add[m, n, Multiply[2, p], 1], 0], Or[IntegerQ[n], Not[IntegerQ[m]]]}
result:     Add[Multiply[Power[c, p], Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, p]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1]], Multiply[1, Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], ExpandToSum[Add[Multiply[g, Add[m, n, Multiply[2, p], 1], Add[Multiply[Power[e, Multiply[2, p]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], Multiply[-1, Power[c, p], Power[Add[d, Multiply[e, x]], Multiply[2, p]]]]], Multiply[-1, Power[c, p], Add[Multiply[e, f], Multiply[-1, d, g]], Add[m, Multiply[2, p]], Power[Add[d, Multiply[e, x]], Add[Multiply[2, p], Multiply[-1, 1]]]]], x]], x]]]
```

### 1.2.1.4 #97 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `IntegerQ[p]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #19, `OSR.Rubi.rubi01_02_01_04Version4_16Rule019TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 0], NeQ[Add[m, n, Multiply[2, p], 1], 0], Or[IntegerQ[n], Not[IntegerQ[m]]]}
result:     Add[Multiply[Power[c, p], Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, p]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1]], Multiply[1, Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], ExpandToSum[Add[Multiply[g, Add[m, n, Multiply[2, p], 1], Add[Multiply[Power[e, Multiply[2, p]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], Multiply[-1, Power[c, p], Power[Add[d, Multiply[e, x]], Multiply[2, p]]]]], Multiply[-1, Power[c, p], Add[Multiply[e, f], Multiply[-1, d, g]], Add[m, Multiply[2, p]], Power[Add[d, Multiply[e, x]], Add[Multiply[2, p], Multiply[-1, 1]]]]], x]], x]]]
```

### 1.2.1.4 #96 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_real`.
- Review: `IntegerQ[p]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 0], NeQ[Add[m, n, Multiply[2, p], 1], 0], Or[IntegerQ[n], Not[IntegerQ[m]]]}
result:     Add[Multiply[Power[c, p], Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, p]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1]], Multiply[1, Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], ExpandToSum[Add[Multiply[g, Add[m, n, Multiply[2, p], 1], Add[Multiply[Power[e, Multiply[2, p]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], Multiply[-1, Power[c, p], Power[Add[d, Multiply[e, x]], Multiply[2, p]]]]], Multiply[-1, Power[c, p], Add[Multiply[e, f], Multiply[-1, d, g]], Add[m, Multiply[2, p]], Power[Add[d, Multiply[e, x]], Add[Multiply[2, p], Multiply[-1, 1]]]]], x]], x]]]
```

### 1.2.1.4 #96 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction_holds_complex`.
- Review: `IntegerQ[p]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 0], NeQ[Add[m, n, Multiply[2, p], 1], 0], Or[IntegerQ[n], Not[IntegerQ[m]]]}
result:     Add[Multiply[Power[c, p], Power[Add[d, Multiply[e, x]], Add[m, Multiply[2, p]]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1]], Multiply[1, Power[Multiply[g, Power[e, Multiply[2, p]], Add[m, n, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], ExpandToSum[Add[Multiply[g, Add[m, n, Multiply[2, p], 1], Add[Multiply[Power[e, Multiply[2, p]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], Multiply[-1, Power[c, p], Power[Add[d, Multiply[e, x]], Multiply[2, p]]]]], Multiply[-1, Power[c, p], Add[Multiply[e, f], Multiply[-1, d, g]], Add[m, Multiply[2, p]], Power[Add[d, Multiply[e, x]], Add[Multiply[2, p], Multiply[-1, 1]]]]], x]], x]]]
```
