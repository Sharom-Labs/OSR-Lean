# Chapter05.Section05_03_07.ProofsRules015To020: 5.3.7 Miscellaneous inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_07/ProofsRules015To020.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.7 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex`.
- Review: `EqQ[Add[b, Power[c, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #59, `OSR.Rubi.rubi01_01_02_08Rule059SqrtLinearOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Atan[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Add[Multiply[Atan[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]], Log[x]], Multiply[-1, Star[c, Int[Multiply[Log[x], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 5.3.7 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex`.
- Review: `EqQ[Add[b, Power[c, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #59, `OSR.Rubi.rubi01_01_02_08Rule059SqrtLinearOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.7).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Acot[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Add[Multiply[Acot[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]], Log[x]], Star[c, Int[Multiply[Log[x], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]
```

### 5.3.7 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `EqQ[Add[b, Power[c, 2]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #16, `OSR.Rubi.rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm` (similarity 0.64).

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], Atan[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Multiply[1, Power[c, -1], Log[Atan[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]]]
```

### 5.3.7 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `EqQ[Add[b, Power[c, 2]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #16, `OSR.Rubi.rubi02_03Rule016ExpOfBinomialInLinearOverLinearClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm` (similarity 0.64).

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], Acot[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Multiply[-1, Power[c, -1], Log[Acot[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]]]
```
