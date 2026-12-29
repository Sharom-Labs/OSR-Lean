# Chapter07.Section07_03_04.ProofsRules027To095: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules027To095.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.4 #32 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.67).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Add[Multiply[-1, b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
```

### 7.3.4 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.67).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Add[Multiply[-1, b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
```

### 7.3.4 #95 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.63).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[x, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]]], -1]], x]]
```

### 7.3.4 #95 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.63).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[x, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]]], -1]], x]]
```

### 7.3.4 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #140, `OSR.Rubi.rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x]]
```

### 7.3.4 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #140, `OSR.Rubi.rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x]]
```

### 7.3.4 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.6).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Add[Multiply[-1, b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
```

### 7.3.4 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #120, `OSR.Rubi.rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.6).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Add[Multiply[-1, b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
```
