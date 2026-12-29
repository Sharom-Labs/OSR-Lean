# Chapter01.Section01_02_03_03.ProofsPolynomialReductions: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.3 #39 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule039TwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.3 #12, `OSR.Rubi.rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules012To013WithPowersOfBinomial` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, n, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[p, 0], NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0], IGtQ[n, 0], Not[IGtQ[q, 0]]}
result:     Add[Multiply[Power[c, p], Power[x, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]], Multiply[-1, d, Power[c, p], Add[Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]]], x]], x]]
```

### 1.2.3.3 #39 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule039TwoBinomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule039TwoBinomialPowersReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.3 #12, `OSR.Rubi.rubi01_01_03_03Rule012TwoBinomialPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules012To013WithPowersOfBinomial` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, n, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[p, 0], NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0], IGtQ[n, 0], Not[IGtQ[q, 0]]}
result:     Add[Multiply[Power[c, p], Power[x, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]], Multiply[-1, d, Power[c, p], Add[Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]]], x]], x]]
```

### 1.2.3.3 #38 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #20, `OSR.Rubi.rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[p, 0], NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0], IGtQ[n, 0], Not[IGtQ[q, 0]]}
result:     Add[Multiply[Power[c, p], Power[x, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]], Multiply[-1, d, Power[c, p], Add[Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]]], x]], x]]
```

### 1.2.3.3 #38 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[e, 0]`; `NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0]`; `NeQ[c, 0]`; `IntegerQ[n]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #20, `OSR.Rubi.rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[p, 0], NeQ[Add[Multiply[2, n, p], Multiply[n, q], 1], 0], IGtQ[n, 0], Not[IGtQ[q, 0]]}
result:     Add[Multiply[Power[c, p], Power[x, Add[Multiply[2, n, p], Multiply[-1, n], 1]], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, 1]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], ExpandToSum[Add[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Multiply[-1, Power[c, p], Power[x, Multiply[2, n, p]]], Multiply[-1, d, Power[c, p], Add[Multiply[2, n, p], Multiply[-1, n], 1], Power[x, Add[Multiply[2, n, p], Multiply[-1, n]]], Power[Multiply[e, Add[Multiply[2, n, p], Multiply[n, q], 1]], -1]]], x]], x]]
```
