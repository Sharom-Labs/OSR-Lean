# Chapter01.Section01_02_03_03.ProofsRules066To067OfBinomialByExpansion: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsRules066To067OfBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.3 #67 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if c = 0, and for p = 0 wherever both bases of the power p allow it.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (same family).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, m.]]], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[m, Multiply[-1, n], 1], 0]}
result:     Add[Star[A, Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]], Star[B, Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]]
```

### 1.2.3.3 #67 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if c = 0, and for p = 0 wherever both bases of the power p allow it.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (same family).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, m.]]], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[m, Multiply[-1, n], 1], 0]}
result:     Add[Star[A, Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]], Star[B, Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]]
```

### 1.2.3.3 #66 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if c = 0, and for p = 0 wherever both bases of the power p allow it.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.64).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, m.]]], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[m, Multiply[-1, n], 1], 0]}
result:     Add[Star[A, Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]], Star[B, Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]]
```

### 1.2.3.3 #66 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if c = 0, and for p = 0 wherever both bases of the power p allow it.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.64).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, m.]]], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[m, Multiply[-1, n], 1], 0]}
result:     Add[Star[A, Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]], Star[B, Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]]
```
