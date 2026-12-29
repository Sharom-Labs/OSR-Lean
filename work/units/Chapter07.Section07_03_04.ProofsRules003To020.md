# Chapter07.Section07_03_04.ProofsRules003To020: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules003To020.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.3.4 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.8).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], p], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[d, -1]], Multiply[-1, Star[Multiply[b, c, p, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #2, `OSR.Rubi.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value. If a power with an integer exponent also has its usual value at base 0, the rule needs more; integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate states that with RUBI's own condition m > 0.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[d, -1]], Multiply[-1, Star[Multiply[b, c, p, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #20 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #48, `OSR.Rubi.rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], x]], Power[Multiply[b, c, d], -1]]
```

### 7.3.4 #19 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #151, `OSR.Rubi.rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.46).

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], x]], Power[Multiply[b, c, d], -1]]
```
