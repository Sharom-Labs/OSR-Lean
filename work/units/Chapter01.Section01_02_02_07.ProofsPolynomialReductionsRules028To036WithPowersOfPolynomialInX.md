# Chapter01.Section01_02_02_07.ProofsPolynomialReductionsRules028To036WithPowersOfPolynomialInX: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsPolynomialReductionsRules028To036WithPowersOfPolynomialInX.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.2.7 #28 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #21, `OSR.Rubi.rubi01_02_02_07Rule021QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Star[Multiply[-1, Power[Power[e, 2], -1]], Int[Multiply[Add[Multiply[C, d], Multiply[-1, B, e], Multiply[-1, C, e, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Star[Multiply[Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], Power[Power[e, 2], -1]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule028PolynomialInXSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #21, `OSR.Rubi.rubi01_02_02_07Rule021QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[P4x_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2], 2], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Star[Multiply[-1, Power[Power[e, 2], -1]], Int[Multiply[Add[Multiply[C, d], Multiply[-1, B, e], Multiply[-1, C, e, Power[x, 2]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Star[Multiply[Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], Power[Power[e, 2], -1]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]]
```

### 1.2.2.7 #35 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[C, Power[x, Add[m, Multiply[-1, 1]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, e, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, C, d, Add[m, Multiply[-1, 1]]], Multiply[-1, Add[Multiply[A, c, e, Add[m, 1]], Multiply[-1, C, Add[Multiply[a, e, Add[m, Multiply[-1, 1]]], Multiply[b, d, m]]]], Power[x, 2]], Multiply[-1, Add[Multiply[B, c, e, Add[m, 1]], Multiply[-1, C, Add[Multiply[b, e, m], Multiply[c, d, Add[m, 1]]]]], Power[x, 4]]], x]], x]]]]]
```

### 1.2.2.7 #35 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule035PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[C, Power[x, Add[m, Multiply[-1, 1]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, e, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, C, d, Add[m, Multiply[-1, 1]]], Multiply[-1, Add[Multiply[A, c, e, Add[m, 1]], Multiply[-1, C, Add[Multiply[a, e, Add[m, Multiply[-1, 1]]], Multiply[b, d, m]]]], Power[x, 2]], Multiply[-1, Add[Multiply[B, c, e, Add[m, 1]], Multiply[-1, C, Add[Multiply[b, e, m], Multiply[c, d, Add[m, 1]]]]], Power[x, 4]]], x]], x]]]]]
```

### 1.2.2.7 #36 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[C, Power[x, Add[m, Multiply[-1, 1]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, e, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, C, d, Add[m, Multiply[-1, 1]]], Multiply[-1, Add[Multiply[A, c, e, Add[m, 1]], Multiply[-1, C, a, e, Add[m, Multiply[-1, 1]]]], Power[x, 2]], Multiply[-1, Add[Multiply[B, c, e, Add[m, 1]], Multiply[-1, C, c, d, Add[m, 1]]], Power[x, 4]]], x]], x]]]]]
```

### 1.2.2.7 #36 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule036PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[C, Power[x, Add[m, Multiply[-1, 1]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, e, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, C, d, Add[m, Multiply[-1, 1]]], Multiply[-1, Add[Multiply[A, c, e, Add[m, 1]], Multiply[-1, C, a, e, Add[m, Multiply[-1, 1]]]], Power[x, 2]], Multiply[-1, Add[Multiply[B, c, e, Add[m, 1]], Multiply[-1, C, c, d, Add[m, 1]]], Power[x, 4]]], x]], x]]]]]
```
