# Chapter01.Section01_02_02_07.ProofsPolynomialReductionsRules037To038AndUnreleasedRule025OfPolynomialInXSquaredByReduction: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsPolynomialReductionsRules037To038AndUnreleasedRule025OfPolynomialInXSquaredByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.2.7 #37 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[a, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[A, Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, B, d, Add[m, 1]], Multiply[-1, A, Add[Multiply[a, e, Add[m, 1]], Multiply[b, d, Add[m, 2]]]], Multiply[Add[Multiply[a, C, d, Add[m, 1]], Multiply[-1, A, Add[Multiply[b, e, Add[m, 2]], Multiply[c, d, Add[m, 3]]]]], Power[x, 2]], Multiply[-1, A, c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #37 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule037PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[a, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[A, Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, B, d, Add[m, 1]], Multiply[-1, A, Add[Multiply[a, e, Add[m, 1]], Multiply[b, d, Add[m, 2]]]], Multiply[Add[Multiply[a, C, d, Add[m, 1]], Multiply[-1, A, Add[Multiply[b, e, Add[m, 2]], Multiply[c, d, Add[m, 3]]]]], Power[x, 2]], Multiply[-1, A, c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #25 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, q], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2]], EqQ[Expon[P4x, x], 4], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IGtQ[q, 0]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[C, x, Power[Add[d, Multiply[e, Power[x, 2]]], q], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[Multiply[2, q], 3]], -1]], Multiply[1, Power[Multiply[c, Add[Multiply[2, q], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[A, c, d, Add[Multiply[2, q], 3]], Multiply[-1, a, C, d], Multiply[Add[Multiply[c, Add[Multiply[B, d], Multiply[A, e]], Add[Multiply[2, q], 3]], Multiply[-1, C, Add[Multiply[2, b, d], Multiply[a, e], Multiply[2, a, e, q]]]], Power[x, 2]], Multiply[Add[Multiply[B, c, e, Add[Multiply[2, q], 3]], Multiply[-1, 2, C, Add[Multiply[b, e], Multiply[-1, c, d, q], Multiply[b, e, q]]]], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #25 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule025QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, q], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2]], EqQ[Expon[P4x, x], 4], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IGtQ[q, 0]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[C, x, Power[Add[d, Multiply[e, Power[x, 2]]], q], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[Multiply[2, q], 3]], -1]], Multiply[1, Power[Multiply[c, Add[Multiply[2, q], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[A, c, d, Add[Multiply[2, q], 3]], Multiply[-1, a, C, d], Multiply[Add[Multiply[c, Add[Multiply[B, d], Multiply[A, e]], Add[Multiply[2, q], 3]], Multiply[-1, C, Add[Multiply[2, b, d], Multiply[a, e], Multiply[2, a, e, q]]]], Power[x, 2]], Multiply[Add[Multiply[B, c, e, Add[Multiply[2, q], 3]], Multiply[-1, 2, C, Add[Multiply[b, e], Multiply[-1, c, d, q], Multiply[b, e, q]]]], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #38 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[a, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.62).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[A, Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, B, d, Add[m, 1]], Multiply[-1, A, a, e, Add[m, 1]], Multiply[Add[Multiply[a, C, d, Add[m, 1]], Multiply[-1, A, c, d, Add[m, 3]]], Power[x, 2]], Multiply[-1, A, c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #38 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule038PolynomialInXSquaredTimesXPowerTimesTwoPolynomialPowersReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 2]`; `NeQ[a, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.62).

```
pattern:    Int[Multiply[Px_, Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, Power[x, 2], 2], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 2]], Set[C, Coeff[Px, x, 4]]}, Add[Multiply[A, Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, B, d, Add[m, 1]], Multiply[-1, A, a, e, Add[m, 1]], Multiply[Add[Multiply[a, C, d, Add[m, 1]], Multiply[-1, A, c, d, Add[m, 3]]], Power[x, 2]], Multiply[-1, A, c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```
