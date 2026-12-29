# Chapter01.Section01_02_01_03.ProofsReductionsWeakestRules114To116OfTwoLinearPowersAndQuadraticPower: 1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_03/ProofsReductionsWeakestRules114To116OfTwoLinearPowersAndQuadraticPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.3 #116 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction_holds_real`.
- Review: `IntegerQ[n]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #49, `OSR.Rubi.rubi01_02_01_03Version4_16Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, p}, x], IGtQ[n, 1], NeQ[Add[m, n, Multiply[2, p], 1], 0]}
result:     Add[Multiply[Power[g, n], Power[Add[d, Multiply[e, x]], Add[m, n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Power[e, Add[n, Multiply[-1, 1]]], Add[m, n, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[c, Power[e, n], Add[m, n, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], ExpandToSum[Add[Multiply[c, Power[e, n], Add[m, n, Multiply[2, p], 1], Power[Add[f, Multiply[g, x]], n]], Multiply[-1, c, Power[g, n], Add[m, n, Multiply[2, p], 1], Power[Add[d, Multiply[e, x]], n]], Multiply[-1, Power[g, n], Power[Add[d, Multiply[e, x]], Add[n, Multiply[-1, 2]]], Add[Multiply[b, d, e, Add[p, 1]], Multiply[a, Power[e, 2], Add[m, n, Multiply[-1, 1]]], Multiply[-1, c, Power[d, 2], Add[m, n, Multiply[2, p], 1]], Multiply[-1, e, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, n, p], x]]]], x]], x]]]
```

### 1.2.1.3 #116 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction_holds_complex`.
- Review: `IntegerQ[n]`; `NeQ[Add[m, n, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #49, `OSR.Rubi.rubi01_02_01_03Version4_16Rule049LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[f., Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, p}, x], IGtQ[n, 1], NeQ[Add[m, n, Multiply[2, p], 1], 0]}
result:     Add[Multiply[Power[g, n], Power[Add[d, Multiply[e, x]], Add[m, n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Power[e, Add[n, Multiply[-1, 1]]], Add[m, n, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[c, Power[e, n], Add[m, n, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], ExpandToSum[Add[Multiply[c, Power[e, n], Add[m, n, Multiply[2, p], 1], Power[Add[f, Multiply[g, x]], n]], Multiply[-1, c, Power[g, n], Add[m, n, Multiply[2, p], 1], Power[Add[d, Multiply[e, x]], n]], Multiply[-1, Power[g, n], Power[Add[d, Multiply[e, x]], Add[n, Multiply[-1, 2]]], Add[Multiply[b, d, e, Add[p, 1]], Multiply[a, Power[e, 2], Add[m, n, Multiply[-1, 1]]], Multiply[-1, c, Power[d, 2], Add[m, n, Multiply[2, p], 1]], Multiply[-1, e, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, n, p], x]]]], x]], x]]]
```
