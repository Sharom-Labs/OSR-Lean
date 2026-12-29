# Chapter01.Section01_02_02_07.ProofsPolynomialDegree: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsPolynomialDegree.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 1.2.2.7 #41 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.79).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[b, Add[q, Multiply[-1, 4]], Power[x, 2]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #41 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule041PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.79).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[b, Add[q, Multiply[-1, 4]], Power[x, 2]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #42 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #42 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule042PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.69).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Star[Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[b, Add[q, Multiply[-1, 4]], Power[x, 2]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule029PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.69).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Star[Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[b, Add[q, Multiply[-1, 4]], Power[x, 2]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.66).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Star[Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```

### 1.2.2.7 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule030PolynomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[Expon[Px, x], Multiply[-1, 3]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.66).

```
pattern:    Int[Multiply[Px_, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x]}
result:     With[{Set[q, Expon[Px, x]]}, Condition[Add[Multiply[Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 5]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Star[Multiply[1, Power[Multiply[c, e, Add[q, Multiply[-1, 3]]], -1]], Int[Multiply[Add[Multiply[c, e, Add[q, Multiply[-1, 3]], Px], Multiply[-1, Coeff[Px, x, q], Power[x, Add[q, Multiply[-1, 6]]], Add[d, Multiply[e, Power[x, 2]]], Add[Multiply[a, Add[q, Multiply[-1, 5]]], Multiply[c, Add[q, Multiply[-1, 3]], Power[x, 4]]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]], GtQ[q, 4]]]
```
