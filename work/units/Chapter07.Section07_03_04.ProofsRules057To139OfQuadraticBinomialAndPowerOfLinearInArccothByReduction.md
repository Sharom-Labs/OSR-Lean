# Chapter07.Section07_03_04.ProofsRules057To139OfQuadraticBinomialAndPowerOfLinearInArccothByReduction: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules057To139OfQuadraticBinomialAndPowerOfLinearInArccothByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.4 #58 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.77).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, e, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[c, d], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Add[1, Multiply[-1, c, x]], -1]], x]]]
```

### 7.3.4 #58 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.77).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, e, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[c, d], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Add[1, Multiply[-1, c, x]], -1]], x]]]
```

### 7.3.4 #128 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Log[Add[f_, Multiply[g., x_]]], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], EqQ[Add[Multiply[Power[c, 2], Power[f, 2]], Multiply[-1, Power[g, 2]]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Log[Add[f, Multiply[g, x]]], Power[Multiply[b, c, d, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[g, Power[Multiply[b, c, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Add[f, Multiply[g, x]], -1]], x]]]]
```

### 7.3.4 #128 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Log[Add[f_, Multiply[g., x_]]], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], EqQ[Add[Multiply[Power[c, 2], Power[f, 2]], Multiply[-1, Power[g, 2]]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Log[Add[f, Multiply[g, x]]], Power[Multiply[b, c, d, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[g, Power[Multiply[b, c, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, 1]], Power[Add[f, Multiply[g, x]], -1]], x]]]]
```

### 7.3.4 #138 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.73).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], m.], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], IGeQ[m, p]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[m, 1]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Multiply[b, c, d, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[p, Power[Add[m, 1], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[m, 1]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #139 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.73).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], m.], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], IGtQ[m, p]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[m, 1]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Multiply[b, c, d, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[p, Power[Add[m, 1], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[m, 1]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #57 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.68).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, e, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[c, d], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Add[1, Multiply[-1, c, x]], -1]], x]]]
```

### 7.3.4 #57 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.68).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, e, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[c, d], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Add[1, Multiply[-1, c, x]], -1]], x]]]
```
