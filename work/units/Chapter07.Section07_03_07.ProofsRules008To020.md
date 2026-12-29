# Chapter07.Section07_03_07.ProofsRules008To020: 7.3.7 Miscellaneous inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_07/ProofsRules008To020.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

7 open tasks, easiest first.
### 7.3.7 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[b, Power[c, 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #43, `OSR.Rubi.rubi07_03_07Rule043ArctanhOfTanReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.56).

```
pattern:    Int[Atanh[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Add[Multiply[x, Atanh[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]], Multiply[-1, Star[c, Int[Multiply[x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 7.3.7 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule013ArctanhOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[b, Power[c, 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #43, `OSR.Rubi.rubi07_03_07Rule043ArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.56).

```
pattern:    Int[Atanh[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Add[Multiply[x, Atanh[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]], Multiply[-1, Star[c, Int[Multiply[x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 7.3.7 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[b, Power[c, 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #44, `OSR.Rubi.rubi07_03_07Rule044ArccothOfTanReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.56).

```
pattern:    Int[Acoth[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Add[Multiply[x, Acoth[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]], Multiply[-1, Star[c, Int[Multiply[x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 7.3.7 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule014ArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[b, Power[c, 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #44, `OSR.Rubi.rubi07_03_07Rule044ArccothOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.56).

```
pattern:    Int[Acoth[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Add[Multiply[x, Acoth[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]], Multiply[-1, Star[c, Int[Multiply[x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 7.3.7 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule016ArccothOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex`.
- Review: `EqQ[b, Power[c, 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #8, `OSR.Rubi.rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules008To020` (similarity 0.55).

```
pattern:    Int[Multiply[Acoth[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Add[Multiply[Acoth[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]], Log[x]], Multiply[-1, Star[c, Int[Multiply[Log[x], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 7.3.7 #15 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction`. Current proof: `OSR.Rubi.rubi07_03_07Rule015ArctanhOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex`.
- Review: `EqQ[b, Power[c, 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #8, `OSR.Rubi.rubi07_03_07Rule008ArccothOfLinearInExpExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules008To020` (similarity 0.52).

```
pattern:    Int[Multiply[Atanh[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Add[Multiply[Atanh[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]], Log[x]], Multiply[-1, Star[c, Int[Multiply[Log[x], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 7.3.7 #19 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `EqQ[b, Power[c, 2]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #47, `OSR.Rubi.rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules047To050OfLinearPowerByReduction` (similarity 0.36).

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], Atanh[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[b, Power[c, 2]]}
result:     Multiply[1, Power[c, -1], Log[Atanh[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]]]
```
