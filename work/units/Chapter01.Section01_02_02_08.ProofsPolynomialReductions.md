# Chapter01.Section01_02_02_08.ProofsPolynomialReductions: 1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_08/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 1.2.2.8 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[c, 0]`; `NeQ[Add[q, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #12, `OSR.Rubi.rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x, 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0], GtQ[q, 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[D, Power[Add[d, Multiply[e, x]], q], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[q, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, Add[q, 2]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, D, e, q], Multiply[-1, A, c, d, Add[q, 2]], Multiply[Add[Multiply[b, d, D], Multiply[-1, B, c, d, Add[q, 2]], Multiply[-1, A, c, e, Add[q, 2]]], x], Multiply[Add[Multiply[b, D, e, Add[q, 1]], Multiply[-1, c, Add[Multiply[C, d], Multiply[B, e]], Add[q, 2]]], Power[x, 2]], Multiply[-1, c, Add[Multiply[d, D, q], Multiply[C, e, Add[q, 2]]], Power[x, 3]]], x]], x]]]]]
```

### 1.2.2.8 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[c, 0]`; `NeQ[Add[q, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #12, `OSR.Rubi.rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x, 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0], GtQ[q, 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[D, Power[Add[d, Multiply[e, x]], q], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[q, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, Add[q, 2]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, D, e, q], Multiply[-1, A, c, d, Add[q, 2]], Multiply[Add[Multiply[b, d, D], Multiply[-1, B, c, d, Add[q, 2]], Multiply[-1, A, c, e, Add[q, 2]]], x], Multiply[Add[Multiply[b, D, e, Add[q, 1]], Multiply[-1, c, Add[Multiply[C, d], Multiply[B, e]], Add[q, 2]]], Power[x, 2]], Multiply[-1, c, Add[Multiply[d, D, q], Multiply[C, e, Add[q, 2]]], Power[x, 3]]], x]], x]]]]]
```

### 1.2.2.8 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #16, `OSR.Rubi.rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x], LeQ[Expon[Px, x], 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0], LtQ[q, -1]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[-1, Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[1, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[Add[q, 1], Add[Multiply[a, e, Add[Multiply[Power[d, 2], D], Multiply[-1, C, d, e], Multiply[B, Power[e, 2]]]], Multiply[A, d, Add[Multiply[c, Power[d, 2]], Multiply[b, Power[e, 2]]]]]], Multiply[-1, Add[Multiply[e, Add[q, 1], Add[Multiply[A, c, Power[d, 2]], Multiply[a, e, Add[Multiply[d, D], Multiply[-1, C, e]]]]], Multiply[-1, B, d, Add[Multiply[c, Power[d, 2], Add[q, 1]], Multiply[b, Power[e, 2], Add[q, 2]]]], Multiply[-1, b, Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[-1, A, Power[e, 3], Add[q, 2]]]]], x], Multiply[Add[q, 1], Add[Multiply[D, e, Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], Multiply[c, d, Add[Multiply[C, Power[d, 2]], Multiply[-1, e, Add[Multiply[B, d], Multiply[-1, A, e]]]]]], Power[x, 2]], Multiply[c, Add[q, 3], Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[x, 3]]], x]], x]]]]
```

### 1.2.2.8 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #16, `OSR.Rubi.rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolyQ[Px, x], LeQ[Expon[Px, x], 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0], LtQ[q, -1]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[-1, Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[1, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[Add[q, 1], Add[Multiply[a, e, Add[Multiply[Power[d, 2], D], Multiply[-1, C, d, e], Multiply[B, Power[e, 2]]]], Multiply[A, d, Add[Multiply[c, Power[d, 2]], Multiply[b, Power[e, 2]]]]]], Multiply[-1, Add[Multiply[e, Add[q, 1], Add[Multiply[A, c, Power[d, 2]], Multiply[a, e, Add[Multiply[d, D], Multiply[-1, C, e]]]]], Multiply[-1, B, d, Add[Multiply[c, Power[d, 2], Add[q, 1]], Multiply[b, Power[e, 2], Add[q, 2]]]], Multiply[-1, b, Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[-1, A, Power[e, 3], Add[q, 2]]]]], x], Multiply[Add[q, 1], Add[Multiply[D, e, Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]]], Multiply[c, d, Add[Multiply[C, Power[d, 2]], Multiply[-1, e, Add[Multiply[B, d], Multiply[-1, A, e]]]]]], Power[x, 2]], Multiply[c, Add[q, 3], Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[x, 3]]], x]], x]]]]
```

### 1.2.2.8 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #43, `OSR.Rubi.rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x], LeQ[Expon[Px, x], 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0], LtQ[q, -1]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[-1, Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[1, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[Add[q, 1], Add[Multiply[a, e, Add[Multiply[Power[d, 2], D], Multiply[-1, C, d, e], Multiply[B, Power[e, 2]]]], Multiply[A, d, c, Power[d, 2]]]], Multiply[-1, Add[Multiply[e, Add[q, 1], Add[Multiply[A, c, Power[d, 2]], Multiply[a, e, Add[Multiply[d, D], Multiply[-1, C, e]]]]], Multiply[-1, B, d, c, Power[d, 2], Add[q, 1]]], x], Multiply[Add[q, 1], Add[Multiply[D, e, a, Power[e, 2]], Multiply[c, d, Add[Multiply[C, Power[d, 2]], Multiply[-1, e, Add[Multiply[B, d], Multiply[-1, A, e]]]]]], Power[x, 2]], Multiply[c, Add[q, 3], Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[x, 3]]], x]], x]]]]
```

### 1.2.2.8 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[Add[q, 1], 0]`; `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #43, `OSR.Rubi.rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x], LeQ[Expon[Px, x], 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0], LtQ[q, -1]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[-1, Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[1, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[Add[q, 1], Add[Multiply[a, e, Add[Multiply[Power[d, 2], D], Multiply[-1, C, d, e], Multiply[B, Power[e, 2]]]], Multiply[A, d, c, Power[d, 2]]]], Multiply[-1, Add[Multiply[e, Add[q, 1], Add[Multiply[A, c, Power[d, 2]], Multiply[a, e, Add[Multiply[d, D], Multiply[-1, C, e]]]]], Multiply[-1, B, d, c, Power[d, 2], Add[q, 1]]], x], Multiply[Add[q, 1], Add[Multiply[D, e, a, Power[e, 2]], Multiply[c, d, Add[Multiply[C, Power[d, 2]], Multiply[-1, e, Add[Multiply[B, d], Multiply[-1, A, e]]]]]], Power[x, 2]], Multiply[c, Add[q, 3], Add[Multiply[Power[d, 3], D], Multiply[-1, C, Power[d, 2], e], Multiply[B, d, Power[e, 2]], Multiply[-1, A, Power[e, 3]]], Power[x, 3]]], x]], x]]]]
```

### 1.2.2.8 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_real`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[c, 0]`; `NeQ[Add[q, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #73, `OSR.Rubi.rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction` (similarity 0.72).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x, 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0], GtQ[q, 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[D, Power[Add[d, Multiply[e, x]], q], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[q, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, Add[q, 2]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, D, e, q], Multiply[-1, A, c, d, Add[q, 2]], Multiply[-1, c, Add[Multiply[B, d, Add[q, 2]], Multiply[A, e, Add[q, 2]]], x], Multiply[-1, c, Add[Multiply[C, d], Multiply[B, e]], Add[q, 2], Power[x, 2]], Multiply[-1, c, Add[Multiply[d, D, q], Multiply[C, e, Add[q, 2]]], Power[x, 3]]], x]], x]]]]]
```

### 1.2.2.8 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_complex`.
- Review: `LeQ[Expon[Px, x], 3]`; `NeQ[c, 0]`; `NeQ[Add[q, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #73, `OSR.Rubi.rubi01_02_01_04Version4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule073LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction` (similarity 0.72).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], PolyQ[Px, x, 3], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0], GtQ[q, 0]}
result:     With[{Set[A, Coeff[Px, x, 0]], Set[B, Coeff[Px, x, 1]], Set[C, Coeff[Px, x, 2]], Set[D, Coeff[Px, x, 3]]}, Add[Multiply[D, Power[Add[d, Multiply[e, x]], q], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[c, Add[q, 2]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, Add[q, 2]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, Multiply[-1, 1]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[a, D, e, q], Multiply[-1, A, c, d, Add[q, 2]], Multiply[-1, c, Add[Multiply[B, d, Add[q, 2]], Multiply[A, e, Add[q, 2]]], x], Multiply[-1, c, Add[Multiply[C, d], Multiply[B, e]], Add[q, 2], Power[x, 2]], Multiply[-1, c, Add[Multiply[d, D, q], Multiply[C, e, Add[q, 2]]], Power[x, 3]]], x]], x]]]]]
```
