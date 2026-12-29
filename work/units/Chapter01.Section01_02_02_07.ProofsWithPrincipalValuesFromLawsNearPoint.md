# Chapter01.Section01_02_02_07.ProofsWithPrincipalValuesFromLawsNearPoint: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsWithPrincipalValuesFromLawsNearPoint.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 1.2.2.7 #37 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #34, `OSR.Rubi.rubi01_02_02_07UnreleasedRule034QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.82).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]], Not[GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, C, Power[Multiply[e, q], -1], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[1, Power[Multiply[c, e], -1], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #37 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule037PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #34, `OSR.Rubi.rubi01_02_02_07UnreleasedRule034QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.82).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]], Not[GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, C, Power[Multiply[e, q], -1], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[1, Power[Multiply[c, e], -1], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #25 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.82).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]], Not[GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Star[Multiply[-1, C, Power[Multiply[e, q], -1]], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Star[Multiply[1, Power[Multiply[c, e], -1]], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule025PolynomialInXSquaredTimesTwoPolynomialPowersExpansion_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.82).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]], Not[GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Star[Multiply[-1, C, Power[Multiply[e, q], -1]], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Star[Multiply[1, Power[Multiply[c, e], -1]], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #38 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.76).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, C, Power[Multiply[e, q], -1], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[1, Power[Multiply[c, e], -1], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #38 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule038PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.76).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, C, Power[Multiply[e, q], -1], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[1, Power[Multiply[c, e], -1], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #26 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.74).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Star[Multiply[-1, C, Power[Multiply[e, q], -1]], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Star[Multiply[1, Power[Multiply[c, e], -1]], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule026PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`; `NeQ[Rt[Multiply[c, Power[a, -1]], 2], 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.74).

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], PosQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[c, Power[a, -1]], 2]], Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Star[Multiply[-1, C, Power[Multiply[e, q], -1]], Int[Multiply[Add[1, Multiply[-1, q, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Star[Multiply[1, Power[Multiply[c, e], -1]], Int[Multiply[Add[Multiply[A, c, e], Multiply[a, C, d, q], Multiply[Add[Multiply[B, c, e], Multiply[-1, C, Add[Multiply[c, d], Multiply[-1, a, e, q]]]], Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```
