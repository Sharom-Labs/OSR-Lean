# Chapter07.Section07_03_04.ProofsInverseHyperbolicQuadraticPole: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsInverseHyperbolicQuadraticPole.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.3.4 #62 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[b, d, Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.79).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, d, Add[p, 1]], -1]], Star[Multiply[1, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Multiply[x, Add[1, Multiply[c, x]]], -1]], x]]]
```

### 7.3.4 #62 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule062PowerOfLinearInArccothOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[b, d, Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.79).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, d, Add[p, 1]], -1]], Star[Multiply[1, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Multiply[x, Add[1, Multiply[c, x]]], -1]], x]]]
```

### 7.3.4 #61 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[b, d, Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.7).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, d, Add[p, 1]], -1]], Star[Multiply[1, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[x, Add[1, Multiply[c, x]]], -1]], x]]]
```

### 7.3.4 #61 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest`. Current proof: `OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionWithoutOrderTest_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Multiply[b, d, Add[p, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The sign test on p is not needed. The displayed formula is proved under the quadratic relation and the nonzero denominator.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.7).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, d, Add[p, 1]], -1]], Star[Multiply[1, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[x, Add[1, Multiply[c, x]]], -1]], x]]]
```
