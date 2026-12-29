# Chapter01.Section01_01_02_12.ProofsPolynomialReductions: 1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_12/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

14 open tasks, easiest first.
### 1.1.2.12 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, p}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[m, -1]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[d, Multiply[e, x]], x]], Set[R, PolynomialRemainder[Pq, Add[d, Multiply[e, x]], x]]}, Add[Multiply[e, R, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[m, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Star[Multiply[1, Power[Multiply[Add[m, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[Add[m, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], Qx], Multiply[b, d, R, Add[m, 1]], Multiply[-1, b, e, R, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.12 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule013LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, p}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[m, -1]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[d, Multiply[e, x]], x]], Set[R, PolynomialRemainder[Pq, Add[d, Multiply[e, x]], x]]}, Add[Multiply[e, R, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[m, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Star[Multiply[1, Power[Multiply[Add[m, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[Add[m, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], Qx], Multiply[b, d, R, Add[m, 1]], Multiply[-1, b, e, R, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.12 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #79, `OSR.Rubi.rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IGtQ[m, 0]]}
result:     With[{Set[q, Expon[Pq, x]], Set[f, Coeff[Pq, x, Expon[Pq, x]]]}, Condition[Add[Multiply[f, Power[Add[d, Multiply[e, x]], Add[m, q, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Power[e, Add[q, Multiply[-1, 1]]], Add[m, q, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1], Pq], Multiply[-1, b, f, Add[m, q, Multiply[2, p], 1], Power[Add[d, Multiply[e, x]], q]], Multiply[-1, 2, e, f, Add[m, p, q], Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 2]]], Add[Multiply[a, e], Multiply[-1, b, d, x]]]], x]], x]]], NeQ[Add[m, q, Multiply[2, p], 1], 0]]]
```

### 1.1.2.12 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule007LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #79, `OSR.Rubi.rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IGtQ[m, 0]]}
result:     With[{Set[q, Expon[Pq, x]], Set[f, Coeff[Pq, x, Expon[Pq, x]]]}, Condition[Add[Multiply[f, Power[Add[d, Multiply[e, x]], Add[m, q, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Power[e, Add[q, Multiply[-1, 1]]], Add[m, q, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1], Pq], Multiply[-1, b, f, Add[m, q, Multiply[2, p], 1], Power[Add[d, Multiply[e, x]], q]], Multiply[-1, 2, e, f, Add[m, p, q], Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 2]]], Add[Multiply[a, e], Multiply[-1, b, d, x]]]], x]], x]]], NeQ[Add[m, q, Multiply[2, p], 1], 0]]]
```

### 1.1.2.12 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[R, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[S, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[-1, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Add[Multiply[a, Add[Multiply[e, R], Multiply[-1, d, S]]], Multiply[Add[Multiply[b, d, R], Multiply[a, e, S]], x]], Power[Multiply[2, a, Add[p, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], Qx], Multiply[b, Power[d, 2], R, Add[Multiply[2, p], 3]], Multiply[-1, a, e, Add[Multiply[d, S, m], Multiply[-1, e, R, Add[m, Multiply[2, p], 3]]]], Multiply[e, Add[Multiply[b, d, R], Multiply[a, e, S]], Add[m, Multiply[2, p], 4], x]], x]], x]]]]
```

### 1.1.2.12 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule012LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[R, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[S, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[-1, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Add[Multiply[a, Add[Multiply[e, R], Multiply[-1, d, S]]], Multiply[Add[Multiply[b, d, R], Multiply[a, e, S]], x]], Power[Multiply[2, a, Add[p, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], Qx], Multiply[b, Power[d, 2], R, Add[Multiply[2, p], 3]], Multiply[-1, a, e, Add[Multiply[d, S, m], Multiply[-1, e, R, Add[m, Multiply[2, p], 3]]]], Multiply[e, Add[Multiply[b, d, R], Multiply[a, e, S]], Add[m, Multiply[2, p], 4], x]], x]], x]]]]
```

### 1.1.2.12 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[a, 0]`; `NeQ[e, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.3 #17, `OSR.Rubi.rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules016To018WithPowersOfQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e}, x], PolyQ[Pq, x], EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[m, 0]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[Multiply[a, e], Multiply[b, d, x]], x]], Set[R, PolynomialRemainder[Pq, Add[Multiply[a, e], Multiply[b, d, x]], x]]}, Add[Multiply[-1, d, R, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, a, e, Add[p, 1]], -1]], Star[Multiply[d, Power[Multiply[2, a, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, e, Add[p, 1], Qx], Multiply[R, Add[m, Multiply[2, p], 2]]], x]], x]]]]
```

### 1.1.2.12 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule005LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[a, 0]`; `NeQ[e, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.3 #17, `OSR.Rubi.rubi01_01_02_03Rule017TwoQuadraticBinomialPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules016To018WithPowersOfQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e}, x], PolyQ[Pq, x], EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[m, 0]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[Multiply[a, e], Multiply[b, d, x]], x]], Set[R, PolynomialRemainder[Pq, Add[Multiply[a, e], Multiply[b, d, x]], x]]}, Add[Multiply[-1, d, R, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, a, e, Add[p, 1]], -1]], Star[Multiply[d, Power[Multiply[2, a, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, e, Add[p, 1], Qx], Multiply[R, Add[m, Multiply[2, p], 2]]], x]], x]]]]
```

### 1.1.2.12 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], GtQ[m, 0], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[R, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[S, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Add[Multiply[a, S], Multiply[-1, b, R, x]], Power[Multiply[2, a, b, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, b, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, b, Add[p, 1], Add[d, Multiply[e, x]], Qx], Multiply[-1, a, e, S, m], Multiply[b, d, R, Add[Multiply[2, p], 3]], Multiply[b, e, R, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.12 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule010LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], GtQ[m, 0], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[Qx, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[R, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[S, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Add[Multiply[a, S], Multiply[-1, b, R, x]], Power[Multiply[2, a, b, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, b, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, b, Add[p, 1], Add[d, Multiply[e, x]], Qx], Multiply[-1, a, e, S, m], Multiply[b, d, R, Add[Multiply[2, p], 3]], Multiply[b, e, R, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.12 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[And[EqQ[d, 0], True]], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[q, Expon[Pq, x]], Set[f, Coeff[Pq, x, Expon[Pq, x]]]}, Condition[Add[Multiply[f, Power[Add[d, Multiply[e, x]], Add[m, q, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Power[e, Add[q, Multiply[-1, 1]]], Add[m, q, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1], Pq], Multiply[-1, b, f, Add[m, q, Multiply[2, p], 1], Power[Add[d, Multiply[e, x]], q]], Multiply[-1, f, Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 2]]], Add[Multiply[a, Power[e, 2], Add[m, q, Multiply[-1, 1]]], Multiply[-1, b, Power[d, 2], Add[m, q, Multiply[2, p], 1]], Multiply[-1, 2, b, d, e, Add[m, q, p], x]]]], x]], x]]], And[GtQ[q, 1], NeQ[Add[m, q, Multiply[2, p], 1], 0]]]]
```

### 1.1.2.12 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule015LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[And[EqQ[d, 0], True]], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[q, Expon[Pq, x]], Set[f, Coeff[Pq, x, Expon[Pq, x]]]}, Condition[Add[Multiply[f, Power[Add[d, Multiply[e, x]], Add[m, q, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Power[e, Add[q, Multiply[-1, 1]]], Add[m, q, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[b, Power[e, q], Add[m, q, Multiply[2, p], 1], Pq], Multiply[-1, b, f, Add[m, q, Multiply[2, p], 1], Power[Add[d, Multiply[e, x]], q]], Multiply[-1, f, Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 2]]], Add[Multiply[a, Power[e, 2], Add[m, q, Multiply[-1, 1]]], Multiply[-1, b, Power[d, 2], Add[m, q, Multiply[2, p], 1]], Multiply[-1, 2, b, d, e, Add[m, q, p], x]]]], x]], x]]], And[GtQ[q, 1], NeQ[Add[m, q, Multiply[2, p], 1], 0]]]]
```

### 1.1.2.12 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_real`.
- Review: `NeQ[e, 0]`; `NeQ[Coeff[Pq, x, Expon[Pq, x]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.1 #31, `OSR.Rubi.rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[q, Expon[Pq, x]]}, Add[Star[Multiply[Coeff[Pq, x, q], Power[Power[e, q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, q]], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]], Star[Multiply[1, Power[Power[e, q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[Power[e, q], Pq], Multiply[-1, Coeff[Pq, x, q], Power[Add[d, Multiply[e, x]], q]]], x]], x]]]]
```

### 1.1.2.12 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule016LinearPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_complex`.
- Review: `NeQ[e, 0]`; `NeQ[Coeff[Pq, x, Expon[Pq, x]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.1 #31, `OSR.Rubi.rubi01_02_02_01Rule031OneOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], NeQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[And[And[IGtQ[m, 0], RationalQ[a, b, d, e]], Or[IntegerQ[p], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]]}
result:     With[{Set[q, Expon[Pq, x]]}, Add[Star[Multiply[Coeff[Pq, x, q], Power[Power[e, q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, q]], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]], Star[Multiply[1, Power[Power[e, q], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[Power[e, q], Pq], Multiply[-1, Coeff[Pq, x, q], Power[Add[d, Multiply[e, x]], q]]], x]], x]]]]
```
