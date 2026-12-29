# Chapter01.Section01_01_02_11.ProofsPolynomialReductions: 1.1.2.11 P(x) (c x)^m (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_11/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

10 open tasks, easiest first.
### 1.1.2.11 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #78, `OSR.Rubi.rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m}, x], PolyQ[Pq, x], LtQ[p, -1], Not[GtQ[m, 0]]}
result:     With[{Set[Q, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[f, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[g, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[-1, Power[Multiply[c, x], Add[m, 1]], Add[f, Multiply[g, x]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, a, c, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Q], Multiply[f, Add[m, Multiply[2, p], 3]], Multiply[g, Add[m, Multiply[2, p], 4], x]], x]], x]]]]
```

### 1.1.2.11 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule007XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #78, `OSR.Rubi.rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m}, x], PolyQ[Pq, x], LtQ[p, -1], Not[GtQ[m, 0]]}
result:     With[{Set[Q, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[f, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[g, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[-1, Power[Multiply[c, x], Add[m, 1]], Add[f, Multiply[g, x]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, a, c, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, Add[p, 1], Q], Multiply[f, Add[m, Multiply[2, p], 3]], Multiply[g, Add[m, Multiply[2, p], 4], x]], x]], x]]]]
```

### 1.1.2.11 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], Or[Not[IGtQ[m, 0]], IGtQ[Add[p, Multiply[1, Power[2, -1]]], -1]]}
result:     With[{Set[q, Expon[Pq, x]], Set[f, Coeff[Pq, x, Expon[Pq, x]]]}, Condition[Add[Multiply[f, Power[Multiply[c, x], Add[m, q, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Power[c, Add[q, Multiply[-1, 1]]], Add[m, q, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Add[m, q, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[b, Add[m, q, Multiply[2, p], 1], Pq], Multiply[-1, b, f, Add[m, q, Multiply[2, p], 1], Power[x, q]], Multiply[-1, a, f, Add[m, q, Multiply[-1, 1]], Power[x, Add[q, Multiply[-1, 2]]]]], x]], x]]], And[GtQ[q, 1], NeQ[Add[m, q, Multiply[2, p], 1], 0]]]]
```

### 1.1.2.11 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule010XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], Or[Not[IGtQ[m, 0]], IGtQ[Add[p, Multiply[1, Power[2, -1]]], -1]]}
result:     With[{Set[q, Expon[Pq, x]], Set[f, Coeff[Pq, x, Expon[Pq, x]]]}, Condition[Add[Multiply[f, Power[Multiply[c, x], Add[m, q, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Power[c, Add[q, Multiply[-1, 1]]], Add[m, q, Multiply[2, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Add[m, q, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[b, Add[m, q, Multiply[2, p], 1], Pq], Multiply[-1, b, f, Add[m, q, Multiply[2, p], 1], Power[x, q]], Multiply[-1, a, f, Add[m, q, Multiply[-1, 1]], Power[x, Add[q, Multiply[-1, 2]]]]], x]], x]]], And[GtQ[q, 1], NeQ[Add[m, q, Multiply[2, p], 1], 0]]]]
```

### 1.1.2.11 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], LtQ[m, -1], Or[IntegerQ[Multiply[2, p]], NeQ[Expon[Pq, x], 1]]}
result:     With[{Set[Q, PolynomialQuotient[Pq, Multiply[c, x], x]], Set[R, PolynomialRemainder[Pq, Multiply[c, x], x]]}, Add[Multiply[R, Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[a, c, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[a, c, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[a, c, Add[m, 1], Q], Multiply[-1, b, R, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.11 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule008XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], LtQ[m, -1], Or[IntegerQ[Multiply[2, p]], NeQ[Expon[Pq, x], 1]]}
result:     With[{Set[Q, PolynomialQuotient[Pq, Multiply[c, x], x]], Set[R, PolynomialRemainder[Pq, Multiply[c, x], x]]}, Add[Multiply[R, Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[a, c, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[a, c, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[a, c, Add[m, 1], Q], Multiply[-1, b, R, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.11 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #78, `OSR.Rubi.rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Pq, x], LtQ[p, -1], GtQ[m, 0]}
result:     With[{Set[Q, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[f, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[g, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Add[Multiply[a, g], Multiply[-1, b, f, x]], Power[Multiply[2, a, b, Add[p, 1]], -1]], Star[Multiply[c, Power[Multiply[2, a, b, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, b, Add[p, 1], x, Q], Multiply[-1, a, g, m], Multiply[b, f, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.11 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule005XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #78, `OSR.Rubi.rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Pq, x], LtQ[p, -1], GtQ[m, 0]}
result:     With[{Set[Q, PolynomialQuotient[Pq, Add[a, Multiply[b, Power[x, 2]]], x]], Set[f, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 0]], Set[g, Coeff[PolynomialRemainder[Pq, Add[a, Multiply[b, Power[x, 2]]], x], x, 1]]}, Add[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Add[Multiply[a, g], Multiply[-1, b, f, x]], Power[Multiply[2, a, b, Add[p, 1]], -1]], Star[Multiply[c, Power[Multiply[2, a, b, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], ExpandToSum[Add[Multiply[2, a, b, Add[p, 1], x, Q], Multiply[-1, a, g, m], Multiply[b, f, Add[m, Multiply[2, p], 3], x]], x]], x]]]]
```

### 1.1.2.11 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[Coeff[Pq, x, Expon[Pq, x]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], Not[And[IGtQ[m, 0], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[Add[Star[Multiply[Coeff[Pq, x, q], Power[Power[c, q], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, q]], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]], Star[Multiply[1, Power[Power[c, q], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[Power[c, q], Pq], Multiply[-1, Coeff[Pq, x, q], Power[Multiply[c, x], q]]], x]], x]]], Or[EqQ[q, 1], EqQ[Add[m, q, Multiply[2, p], 1], 0]]]]
```

### 1.1.2.11 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_11Rule009XPowerTimesPolynomialTimesQuadraticBinomialPowerExpansion_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[Coeff[Pq, x, Expon[Pq, x]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], Not[And[IGtQ[m, 0], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0]]]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[Add[Star[Multiply[Coeff[Pq, x, q], Power[Power[c, q], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, q]], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]], Star[Multiply[1, Power[Power[c, q], -1]], Int[Multiply[Power[Multiply[c, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], p], ExpandToSum[Add[Multiply[Power[c, q], Pq], Multiply[-1, Coeff[Pq, x, q], Power[Multiply[c, x], q]]], x]], x]]], Or[EqQ[q, 1], EqQ[Add[m, q, Multiply[2, p], 1], 0]]]]
```
