# Chapter01.Section01_02_02_06.ProofsPolynomialReductions: 1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_06/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.2.6 #7 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[Multiply[m, Power[2, -1]]]`; `GtQ[Multiply[m, Power[2, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[x_, m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Pq, Power[x, 2]], GtQ[Expon[Pq, Power[x, 2]], 1], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[d, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 0]], Set[e, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 2]]}, Add[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Add[Multiply[a, b, e], Multiply[-1, d, Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[-1, c, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]], PolynomialQuotient[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x]], Multiply[Power[b, 2], d, Add[Multiply[2, p], 3]], Multiply[-1, 2, a, c, d, Add[Multiply[4, p], 5]], Multiply[-1, a, b, e], Multiply[c, Add[Multiply[4, p], 7], Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], x]], x]]]]
```

### 1.2.2.6 #7 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[Multiply[m, Power[2, -1]]]`; `GtQ[Multiply[m, Power[2, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[x_, m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Pq, Power[x, 2]], GtQ[Expon[Pq, Power[x, 2]], 1], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[d, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 0]], Set[e, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 2]]}, Add[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Add[Multiply[a, b, e], Multiply[-1, d, Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[-1, c, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]], PolynomialQuotient[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x]], Multiply[Power[b, 2], d, Add[Multiply[2, p], 3]], Multiply[-1, 2, a, c, d, Add[Multiply[4, p], 5]], Multiply[-1, a, b, e], Multiply[c, Add[Multiply[4, p], 7], Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], x]], x]]]]
```

### 1.2.2.6 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[Multiply[m, Power[2, -1]]]`; `GtQ[Multiply[m, Power[2, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.74).

```
pattern:    Int[Multiply[Power[x_, m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Pq, Power[x, 2]], GtQ[Expon[Pq, Power[x, 2]], 1], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[Qx, PolynomialQuotient[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x]], Set[d, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 0]], Set[e, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 2]]}, Add[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Add[Multiply[a, b, e], Multiply[-1, d, Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[-1, c, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]], Qx], Multiply[Power[b, 2], d, Add[Multiply[2, p], 3]], Multiply[-1, 2, a, c, d, Add[Multiply[4, p], 5]], Multiply[-1, a, b, e], Multiply[c, Add[Multiply[4, p], 7], Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], x]], x]]]]
```

### 1.2.2.6 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[Multiply[m, Power[2, -1]]]`; `GtQ[Multiply[m, Power[2, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.74).

```
pattern:    Int[Multiply[Power[x_, m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Pq, Power[x, 2]], GtQ[Expon[Pq, Power[x, 2]], 1], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[Qx, PolynomialQuotient[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x]], Set[d, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 0]], Set[e, Coeff[PolynomialRemainder[Multiply[Power[x, m], Pq], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 2]]}, Add[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Add[Multiply[a, b, e], Multiply[-1, d, Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[-1, c, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]], Qx], Multiply[Power[b, 2], d, Add[Multiply[2, p], 3]], Multiply[-1, 2, a, c, d, Add[Multiply[4, p], 5]], Multiply[-1, a, b, e], Multiply[c, Add[Multiply[4, p], 7], Add[Multiply[b, d], Multiply[-1, 2, a, e]], Power[x, 2]]], x]], x]]]]
```

### 1.2.2.6 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, Multiply[4, p], Multiply[2, Expon[Px, x]], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.7).

```
pattern:    Int[Multiply[Px_, Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], PolyQ[Px, Power[x, 2]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[q, Expon[Px, Power[x, 2]]]}, Condition[Add[Multiply[Coeff[Px, Power[x, 2], q], Power[Multiply[d, x], Add[m, Multiply[2, q], Multiply[-1, 3]]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[c, Power[d, Add[Multiply[2, q], Multiply[-1, 3]]], Add[m, Multiply[4, p], Multiply[2, q], 1]], -1]], Int[Multiply[Power[Multiply[d, x], m], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], p], ExpandToSum[Add[Px, Multiply[-1, Coeff[Px, Power[x, 2], q], Power[x, Multiply[2, q]]], Multiply[-1, Coeff[Px, Power[x, 2], q], Add[Multiply[a, Add[m, Multiply[2, q], Multiply[-1, 3]], Power[x, Multiply[2, Add[q, Multiply[-1, 2]]]]], Multiply[b, Add[m, Multiply[2, p], Multiply[2, q], Multiply[-1, 1]], Power[x, Multiply[2, Add[q, Multiply[-1, 1]]]]]], Power[Multiply[c, Add[m, Multiply[4, p], Multiply[2, q], 1]], -1]]], x]], x]], And[GtQ[q, 1], NeQ[Add[m, Multiply[4, p], Multiply[2, q], 1], 0]]]]
```

### 1.2.2.6 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, Multiply[4, p], Multiply[2, Expon[Px, x]], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.7).

```
pattern:    Int[Multiply[Px_, Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], PolyQ[Px, Power[x, 2]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[q, Expon[Px, Power[x, 2]]]}, Condition[Add[Multiply[Coeff[Px, Power[x, 2], q], Power[Multiply[d, x], Add[m, Multiply[2, q], Multiply[-1, 3]]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Power[Multiply[c, Power[d, Add[Multiply[2, q], Multiply[-1, 3]]], Add[m, Multiply[4, p], Multiply[2, q], 1]], -1]], Int[Multiply[Power[Multiply[d, x], m], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], p], ExpandToSum[Add[Px, Multiply[-1, Coeff[Px, Power[x, 2], q], Power[x, Multiply[2, q]]], Multiply[-1, Coeff[Px, Power[x, 2], q], Add[Multiply[a, Add[m, Multiply[2, q], Multiply[-1, 3]], Power[x, Multiply[2, Add[q, Multiply[-1, 2]]]]], Multiply[b, Add[m, Multiply[2, p], Multiply[2, q], Multiply[-1, 1]], Power[x, Multiply[2, Add[q, Multiply[-1, 1]]]]]], Power[Multiply[c, Add[m, Multiply[4, p], Multiply[2, q], 1]], -1]]], x]], x]], And[GtQ[q, 1], NeQ[Add[m, Multiply[4, p], Multiply[2, q], 1], 0]]]]
```
