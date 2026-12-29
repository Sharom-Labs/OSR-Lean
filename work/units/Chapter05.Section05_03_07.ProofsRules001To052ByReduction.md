# Chapter05.Section05_03_07.ProofsRules001To052ByReduction: 5.3.7 Miscellaneous inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_07/ProofsRules001To052ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 5.3.7 #52 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #47, `OSR.Rubi.rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules047To050OfLinearPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Coth[Add[a., Multiply[b., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f}, x], IGtQ[m, 0]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Coth[Add[a, Multiply[b, x]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Sech[Add[Multiply[2, a], Multiply[2, b, x]]]], x]]]]
```

### 5.3.7 #50 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #47, `OSR.Rubi.rubi07_03_07Rule047LinearPowerTimesArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules047To050OfLinearPowerByReduction` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[e., Multiply[f., x_]], m.], Acot[Tanh[Add[a., Multiply[b., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f}, x], IGtQ[m, 0]}
result:     Add[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Acot[Tanh[Add[a, Multiply[b, x]]]], Power[Multiply[f, Add[m, 1]], -1]], Star[Multiply[b, Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Add[e, Multiply[f, x]], Add[m, 1]], Sech[Add[Multiply[2, a], Multiply[2, b, x]]]], x]]]
```

### 5.3.7 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[b, Power[c, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #59, `OSR.Rubi.rubi01_01_02_08Rule059SqrtLinearOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.75).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Atan[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Add[Multiply[x, Atan[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]], Multiply[-1, Star[c, Int[Multiply[x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]]
```

### 5.3.7 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[b, Power[c, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #19, `OSR.Rubi.rubi01_02_01_01Rule019OneOverSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Acot[Multiply[c., x_, Power[Sqrt[Add[a., Multiply[b., Power[x_, 2]]]], -1]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[Add[b, Power[c, 2]], 0]}
result:     Add[Multiply[x, Acot[Multiply[c, x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]]]], Star[c, Int[Multiply[x, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], x]]]
```

### 5.3.7 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule001ArctanOfBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule001ArctanOfBinomialReduction_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[a, 2]], 0]]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[Add[a, b], 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #16, `OSR.Rubi.rubi04_01_12Rule016CosOfBinomialInLinearExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.72).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Atan[Add[a_, Multiply[b., Power[x_, n_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, n}, x]}
result:     Add[Multiply[x, Atan[Add[a, Multiply[b, Power[x, n]]]]], Multiply[-1, Star[Multiply[b, n], Int[Multiply[Power[x, n], Power[Add[1, Power[a, 2], Multiply[2, a, b, Power[x, n]], Multiply[Power[b, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```

### 5.3.7 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule002ArccotOfBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[a, -2]], 0]]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[Add[a, b], -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.69).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Acot[Add[a_, Multiply[b., Power[x_, n_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, n}, x]}
result:     Add[Multiply[x, Acot[Add[a, Multiply[b, Power[x, n]]]]], Star[Multiply[b, n], Int[Multiply[Power[x, n], Power[Add[1, Power[a, 2], Multiply[2, a, b, Power[x, n]], Multiply[Power[b, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```

### 5.3.7 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[b, 0], GtQ[Add[1, Power[a, 2]], 0]]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[Add[a, b], 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Atan[Add[a_, Multiply[b., Power[x_, n_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], RationalQ[m, n], Unequal[Add[m, 1], 0], Unequal[Add[m, 1], n]}
result:     Add[Multiply[Power[x, Add[m, 1]], Atan[Add[a, Multiply[b, Power[x, n]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[b, n, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[1, Power[a, 2], Multiply[2, a, b, Power[x, n]], Multiply[Power[b, 2], Power[x, Multiply[2, n]]]], -1]], x]]]]
```

### 5.3.7 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[b, 0], GtQ[Add[1, Power[a, -2]], 0]]`; `Or[NeQ[n, 0], GtQ[Add[1, Power[Add[a, b], -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.66).

```
pattern:    Int[Multiply[Power[x_, m.], Acot[Add[a_, Multiply[b., Power[x_, n_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], RationalQ[m, n], Unequal[Add[m, 1], 0], Unequal[Add[m, 1], n]}
result:     Add[Multiply[Power[x, Add[m, 1]], Acot[Add[a, Multiply[b, Power[x, n]]]], Power[Add[m, 1], -1]], Star[Multiply[b, n, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, n]], Power[Add[1, Power[a, 2], Multiply[2, a, b, Power[x, n]], Multiply[Power[b, 2], Power[x, Multiply[2, n]]]], -1]], x]]]
```

### 5.3.7 #45 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule045ArctanOfTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule045ArctanOfTanhReduction_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[Tanh[a], 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #43, `OSR.Rubi.rubi07_03_07Rule043ArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.63).

```
pattern:    Int[Atan[Tanh[Add[a., Multiply[b., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x]}
result:     Add[Multiply[x, Atan[Tanh[Add[a, Multiply[b, x]]]]], Multiply[-1, Star[b, Int[Multiply[x, Sech[Add[Multiply[2, a], Multiply[2, b, x]]]], x]]]]
```

### 5.3.7 #48 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule048ArccotOfCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule048ArccotOfCothReduction_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[Tanh[a], 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #43, `OSR.Rubi.rubi07_03_07Rule043ArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.63).

```
pattern:    Int[Acot[Coth[Add[a., Multiply[b., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x]}
result:     Add[Multiply[x, Acot[Coth[Add[a, Multiply[b, x]]]]], Multiply[-1, Star[b, Int[Multiply[x, Sech[Add[Multiply[2, a], Multiply[2, b, x]]]], x]]]]
```

### 5.3.7 #46 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule046ArccotOfTanhReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule046ArccotOfTanhReduction_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[Coth[a], 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #43, `OSR.Rubi.rubi07_03_07Rule043ArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.59).

```
pattern:    Int[Acot[Tanh[Add[a., Multiply[b., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x]}
result:     Add[Multiply[x, Acot[Tanh[Add[a, Multiply[b, x]]]]], Star[b, Int[Multiply[x, Sech[Add[Multiply[2, a], Multiply[2, b, x]]]], x]]]
```

### 5.3.7 #47 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_07Rule047ArctanOfCothReduction`. Current proof: `OSR.Rubi.rubi05_03_07Rule047ArctanOfCothReduction_holds_complex`.
- Review: `Or[NeQ[b, 0], GtQ[Add[1, Power[Coth[a], 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.7 #43, `OSR.Rubi.rubi07_03_07Rule043ArctanhOfTanReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_07.ProofsRules042To046ByReduction` (similarity 0.59).

```
pattern:    Int[Atan[Coth[Add[a., Multiply[b., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x]}
result:     Add[Multiply[x, Atan[Coth[Add[a, Multiply[b, x]]]]], Star[b, Int[Multiply[x, Sech[Add[Multiply[2, a], Multiply[2, b, x]]]], x]]]
```
