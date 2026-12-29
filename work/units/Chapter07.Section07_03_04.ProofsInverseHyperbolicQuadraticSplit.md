# Chapter07.Section07_03_04.ProofsInverseHyperbolicQuadraticSplit: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsInverseHyperbolicQuadraticSplit.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.3.4 #54 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection`. Current proof: `OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_real`.
- Review: `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The exponent orders and the other coefficient tests only select this split.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.79).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], GtQ[p, 0], GtQ[m, 1]}
result:     Add[Star[Multiply[Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p]], x]], Multiply[-1, Star[Multiply[d, Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #54 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection`. Current proof: `OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_complex`.
- Review: `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The exponent orders and the other coefficient tests only select this split.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.79).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], GtQ[p, 0], GtQ[m, 1]}
result:     Add[Star[Multiply[Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p]], x]], Multiply[-1, Star[Multiply[d, Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #53 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection`. Current proof: `OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_real`.
- Review: `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The exponent orders and the other coefficient tests only select this split.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], GtQ[p, 0], GtQ[m, 1]}
result:     Add[Star[Multiply[Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p]], x]], Multiply[-1, Star[Multiply[d, Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #53 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection`. Current proof: `OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_complex`.
- Review: `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The exponent orders and the other coefficient tests only select this split.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], GtQ[p, 0], GtQ[m, 1]}
result:     Add[Star[Multiply[Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p]], x]], Multiply[-1, Star[Multiply[d, Power[f, 2], Power[e, -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Power[Add[d, Multiply[e, Power[x, 2]]], -1]], x]]]]
```
