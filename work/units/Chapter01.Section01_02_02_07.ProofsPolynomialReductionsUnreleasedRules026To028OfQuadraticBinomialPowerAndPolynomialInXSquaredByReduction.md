# Chapter01.Section01_02_02_07.ProofsPolynomialReductionsUnreleasedRules026To028OfQuadraticBinomialPowerAndPolynomialInXSquaredByReduction: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsPolynomialReductionsUnreleasedRules026To028OfQuadraticBinomialPowerAndPolynomialInXSquaredByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.2.7 #26 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, q], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2]], EqQ[Expon[P4x, x], 4], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[q, 0]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[C, x, Power[Add[d, Multiply[e, Power[x, 2]]], q], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[Multiply[2, q], 3]], -1]], Multiply[1, Power[Multiply[c, Add[Multiply[2, q], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[A, c, d, Add[Multiply[2, q], 3]], Multiply[-1, a, C, d], Multiply[Add[Multiply[c, Add[Multiply[B, d], Multiply[A, e]], Add[Multiply[2, q], 3]], Multiply[-1, a, C, e, Add[Multiply[2, q], 1]]], Power[x, 2]], Multiply[Add[Multiply[B, c, e, Add[Multiply[2, q], 3]], Multiply[2, c, C, d, q]], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #26 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule026QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, q], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #20, `OSR.Rubi.rubi01_02_02_07Rule020QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2]], EqQ[Expon[P4x, x], 4], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[q, 0]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[C, x, Power[Add[d, Multiply[e, Power[x, 2]]], q], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[Multiply[2, q], 3]], -1]], Multiply[1, Power[Multiply[c, Add[Multiply[2, q], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[A, c, d, Add[Multiply[2, q], 3]], Multiply[-1, a, C, d], Multiply[Add[Multiply[c, Add[Multiply[B, d], Multiply[A, e]], Add[Multiply[2, q], 3]], Multiply[-1, a, C, e, Add[Multiply[2, q], 1]]], Power[x, 2]], Multiply[Add[Multiply[B, c, e, Add[Multiply[2, q], 3]], Multiply[2, c, C, d, q]], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #28 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[d, 0]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2]], LeQ[Expon[P4x, x], 4], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], ILtQ[q, -1]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Multiply[1, Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, d, Add[Multiply[C, d], Multiply[-1, B, e]]], Multiply[A, Add[Multiply[a, Power[e, 2], Add[Multiply[2, q], 3]], Multiply[2, c, Power[d, 2], Add[q, 1]]]], Multiply[2, d, Add[Multiply[B, c, d], Multiply[-1, A, c, e], Multiply[a, C, e]], Add[q, 1], Power[x, 2]], Multiply[c, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], Add[Multiply[2, q], 5], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #28 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule028QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[d, 0]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[P4x, Power[x, 2]], LeQ[Expon[P4x, x], 4], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], ILtQ[q, -1]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Multiply[1, Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, d, Add[Multiply[C, d], Multiply[-1, B, e]]], Multiply[A, Add[Multiply[a, Power[e, 2], Add[Multiply[2, q], 3]], Multiply[2, c, Power[d, 2], Add[q, 1]]]], Multiply[2, d, Add[Multiply[B, c, d], Multiply[-1, A, c, e], Multiply[a, C, e]], Add[q, 1], Power[x, 2]], Multiply[c, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], Add[Multiply[2, q], 5], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #27 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction_holds_real`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[d, 0]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.58).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2]], LeQ[Expon[P4x, x], 4], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], ILtQ[q, -1]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1]], Multiply[1, Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, d, Add[Multiply[C, d], Multiply[-1, B, e]]], Multiply[A, Add[Multiply[a, Power[e, 2], Add[Multiply[2, q], 3]], Multiply[2, d, Add[Multiply[c, d], Multiply[-1, b, e]], Add[q, 1]]]], Multiply[-1, 2, Add[Multiply[Add[Multiply[B, d], Multiply[-1, A, e]], Add[Multiply[b, e, Add[q, 2]], Multiply[-1, c, d, Add[q, 1]]]], Multiply[-1, C, d, Add[Multiply[b, d], Multiply[a, e, Add[q, 1]]]]], Power[x, 2]], Multiply[c, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], Add[Multiply[2, q], 5], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.7 #27 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_07UnreleasedRule027QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `LeQ[Expon[P4x, x], 2]`; `NeQ[d, 0]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.58).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], P4x_, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[P4x, Power[x, 2]], LeQ[Expon[P4x, x], 4], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], ILtQ[q, -1]}
result:     With[{Set[A, Coeff[P4x, x, 0]], Set[B, Coeff[P4x, x, 2]], Set[C, Coeff[P4x, x, 4]]}, Add[Multiply[-1, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1]], Multiply[1, Power[Multiply[2, d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, d, Add[Multiply[C, d], Multiply[-1, B, e]]], Multiply[A, Add[Multiply[a, Power[e, 2], Add[Multiply[2, q], 3]], Multiply[2, d, Add[Multiply[c, d], Multiply[-1, b, e]], Add[q, 1]]]], Multiply[-1, 2, Add[Multiply[Add[Multiply[B, d], Multiply[-1, A, e]], Add[Multiply[b, e, Add[q, 2]], Multiply[-1, c, d, Add[q, 1]]]], Multiply[-1, C, d, Add[Multiply[b, d], Multiply[a, e, Add[q, 1]]]]], Power[x, 2]], Multiply[c, Add[Multiply[C, Power[d, 2]], Multiply[-1, B, d, e], Multiply[A, Power[e, 2]]], Add[Multiply[2, q], 5], Power[x, 4]]], x]], x]]]]
```
