# Chapter01.Section01_01_02_03.ProofsRules046To052InClosedForm: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRules046To052InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.1.2.3 #52 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate`. Current proof: `OSR.Rubi.rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real`.
- Review: `GtQ[0, Multiply[d, Power[c, -1]]]`; `GtQ[c, 0]`; `GtQ[Add[a, Multiply[-1, b, c, Power[d, -1]]], 0]`; `GeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the SignedAmplitude variant uses the other sign of a and works on both components of the real integrand domain.
- Closest exact range: 1.1.2.3 #51, `OSR.Rubi.rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsWithPrincipalValuesByRotation` (similarity 0.78).
  Reason: Over ℂ the formula also holds for some parameters that are left out.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Power[Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[d, Power[c, -1]]], GtQ[c, 0], GtQ[Add[a, Multiply[-1, b, c, Power[d, -1]]], 0]}
result:     Multiply[-1, Sqrt[Add[a, Multiply[-1, b, c, Power[d, -1]]]], Power[Multiply[Sqrt[c], Rt[Multiply[-1, d, Power[c, -1]], 2]], -1], EllipticE[Acos[Multiply[Rt[Multiply[-1, d, Power[c, -1]], 2], x]], Multiply[b, c, Power[Add[Multiply[b, c], Multiply[-1, a, d]], -1]]]]
```

### 1.1.2.3 #46 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate`. Current proof: `OSR.Rubi.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedFormNondegenerate_holds_real`.
- Review: `GtQ[0, Multiply[d, Power[c, -1]]]`; `GtQ[c, 0]`; `GtQ[Add[a, Multiply[-1, b, c, Power[d, -1]]], 0]`; `GtQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the SignedAmplitude variant uses the other sign of a and works on both components of the real integrand domain.
- Closest exact range: 1.1.2.3 #51, `OSR.Rubi.rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsWithPrincipalValuesByRotation` (similarity 0.72).
  Reason: Over ℂ the formula also holds for some parameters that are left out.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[d, Power[c, -1]]], GtQ[c, 0], GtQ[Add[a, Multiply[-1, b, c, Power[d, -1]]], 0]}
result:     Multiply[-1, Power[Multiply[Sqrt[c], Rt[Multiply[-1, d, Power[c, -1]], 2], Sqrt[Add[a, Multiply[-1, b, c, Power[d, -1]]]]], -1], EllipticF[Acos[Multiply[Rt[Multiply[-1, d, Power[c, -1]], 2], x]], Multiply[b, c, Power[Add[Multiply[b, c], Multiply[-1, a, d]], -1]]]]
```

### 1.1.2.3 #46 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_03Rule046OneOverTwoSqrtsOfQuadraticBinomialClosedForm_holds_complex`.
- Review: `GtQ[0, Multiply[d, Power[c, -1]]]`; `GtQ[c, 0]`; `GtQ[Add[a, Multiply[-1, b, c, Power[d, -1]]], 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ see the variant with a > 0. The conditions are kept: with the first argument φ and the second argument m of the elliptic integral, √(c + d x^2) is √c sin(φ), and √(a + b x^2) is √(a - b c/d) √(1 - m sin(φ)^2). For other values of c or a - b c/d over ℂ, each of these can have the opposite sign on an open set of x.
- Closest exact range: 1.1.2.3 #12, `OSR.Rubi.rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsQuotientBySquareRoot` (similarity 0.61).
  Reason: For a = 0 the result has no value.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[d, Power[c, -1]]], GtQ[c, 0], GtQ[Add[a, Multiply[-1, b, c, Power[d, -1]]], 0]}
result:     Multiply[-1, Power[Multiply[Sqrt[c], Rt[Multiply[-1, d, Power[c, -1]], 2], Sqrt[Add[a, Multiply[-1, b, c, Power[d, -1]]]]], -1], EllipticF[Acos[Multiply[Rt[Multiply[-1, d, Power[c, -1]], 2], x]], Multiply[b, c, Power[Add[Multiply[b, c], Multiply[-1, a, d]], -1]]]]
```
