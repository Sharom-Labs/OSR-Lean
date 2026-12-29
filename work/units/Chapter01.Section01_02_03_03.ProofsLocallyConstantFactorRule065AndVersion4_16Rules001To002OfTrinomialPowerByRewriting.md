# Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRule065AndVersion4_16Rules001To002OfTrinomialPowerByRewriting: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsLocallyConstantFactorRule065AndVersion4_16Rules001To002OfTrinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.3 #1 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.67).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n.]]], q.], Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[Add[d, Multiply[e, Power[x, n]]], Multiply[2, p]], -1], Int[Power[Add[d, Multiply[e, Power[x, n]]], Add[q, Multiply[2, p]]], x]]
```

### 1.2.3.3 #65 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[non2, Multiply[n, Power[2, -1]]]`; `EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]`; `NeQ[Multiply[e1, e2], 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.56).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., Power[x_, non2.]]], q.], Power[Add[d2_, Multiply[e2., Power[x_, non2.]]], q.], Power[Add[a., Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[non2, Multiply[n, Power[2, -1]]], EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]}
result:     Star[Multiply[Power[Add[d1, Multiply[e1, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Add[d2, Multiply[e2, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.3 #65 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[non2, Multiply[n, Power[2, -1]]]`; `EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]`; `NeQ[Multiply[e1, e2], 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.56).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., Power[x_, non2.]]], q.], Power[Add[d2_, Multiply[e2., Power[x_, non2.]]], q.], Power[Add[a., Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[non2, Multiply[n, Power[2, -1]]], EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]}
result:     Star[Multiply[Power[Add[d1, Multiply[e1, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Add[d2, Multiply[e2, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.3 #2 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Version4_16Rule002BinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Version4_16Rule002BinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.56).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n.]]], q.], Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, n]]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, n]]], Multiply[2, p]]], x]]
```
