# Chapter01.Section01_02_03_04.ProofsPolynomialReductions: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.4 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[f, 0]`; `NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IGtQ[p, 0], GtQ[Multiply[2, n, p], Add[n, Multiply[-1, 1]]], Not[IntegerQ[q]], NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]}
result:     Add[Multiply[Power[c, p], Power[Multiply[f, x], Add[m, Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Power[f, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Star[Multiply[1, Power[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1], Add[Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]]]], Multiply[-1, d, Power[c, p], Add[m, Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]]]], x]], x]]]
```

### 1.2.3.4 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[f, 0]`; `NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IGtQ[p, 0], GtQ[Multiply[2, n, p], Add[n, Multiply[-1, 1]]], Not[IntegerQ[q]], NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]}
result:     Add[Multiply[Power[c, p], Power[Multiply[f, x], Add[m, Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Power[f, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Star[Multiply[1, Power[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1], Add[Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]]]], Multiply[-1, d, Power[c, p], Add[m, Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]]]], x]], x]]]
```

### 1.2.3.4 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[f, 0]`; `NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IGtQ[p, 0], GtQ[Multiply[2, n, p], Add[n, Multiply[-1, 1]]], Not[IntegerQ[q]], NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]}
result:     Add[Multiply[Power[c, p], Power[Multiply[f, x], Add[m, Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Power[f, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Star[Multiply[1, Power[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1], Add[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]]]], Multiply[-1, d, Power[c, p], Add[m, Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]]]], x]], x]]]
```

### 1.2.3.4 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[f, 0]`; `NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IGtQ[p, 0], GtQ[Multiply[2, n, p], Add[n, Multiply[-1, 1]]], Not[IntegerQ[q]], NeQ[Add[m, Multiply[2, n, p], Multiply[n, q], 1], 0]}
result:     Add[Multiply[Power[c, p], Power[Multiply[f, x], Add[m, Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Power[f, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Star[Multiply[1, Power[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Multiply[e, Add[m, Multiply[2, n, p], Multiply[n, q], 1], Add[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]]]], Multiply[-1, d, Power[c, p], Add[m, Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]]]], x]], x]]]
```
