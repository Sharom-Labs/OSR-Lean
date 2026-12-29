# Chapter07.Section07_03_04.ProofsRules137To149OfXAndLogOfQuadraticBinomialByExpansion: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules137To149OfXAndLogOfQuadraticBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.3.4 #148 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion`. Current proof: `OSR.Rubi.rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`; `Or[NeQ[c, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #141, `OSR.Rubi.rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.71).

```
pattern:    Int[Multiply[Log[Add[f., Multiply[g., Power[x_, 2]]]], Atanh[Multiply[c., x_]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Star[Add[Log[Add[f, Multiply[g, Power[x, 2]]]], Multiply[-1, Log[Add[1, Multiply[-1, c, x]]]], Multiply[-1, Log[Add[1, Multiply[c, x]]]]], Int[Multiply[Atanh[Multiply[c, x]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[-1, c, x]]], 2], Power[x, -1]], x]]], Star[Multiply[1, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[c, x]]], 2], Power[x, -1]], x]]]
```

### 7.3.4 #148 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion`. Current proof: `OSR.Rubi.rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`; `Or[NeQ[c, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #141, `OSR.Rubi.rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.71).

```
pattern:    Int[Multiply[Log[Add[f., Multiply[g., Power[x_, 2]]]], Atanh[Multiply[c., x_]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Star[Add[Log[Add[f, Multiply[g, Power[x, 2]]]], Multiply[-1, Log[Add[1, Multiply[-1, c, x]]]], Multiply[-1, Log[Add[1, Multiply[c, x]]]]], Int[Multiply[Atanh[Multiply[c, x]], Power[x, -1]], x]], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[-1, c, x]]], 2], Power[x, -1]], x]]], Star[Multiply[1, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[c, x]]], 2], Power[x, -1]], x]]]
```

### 7.3.4 #137 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm`. Current proof: `OSR.Rubi.rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #153, `OSR.Rubi.rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[Add[Multiply[-1, Log[Add[a, Multiply[b, Acoth[Multiply[c, x]]]]]], Log[Add[a, Multiply[b, Atanh[Multiply[c, x]]]]]], Power[Multiply[Power[b, 2], c, d, Add[Acoth[Multiply[c, x]], Multiply[-1, Atanh[Multiply[c, x]]]]], -1]]
```

### 7.3.4 #149 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion`. Current proof: `OSR.Rubi.rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.57).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Log[Add[f., Multiply[g., Power[x_, 2]]]], Acoth[Multiply[c., x_]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{c, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Star[Add[Log[Add[f, Multiply[g, Power[x, 2]]]], Multiply[-1, Log[Multiply[-1, Power[c, 2], Power[x, 2]]]], Multiply[-1, Log[Add[1, Multiply[-1, 1, Power[Multiply[c, x], -1]]]]], Multiply[-1, Log[Add[1, Multiply[1, Power[Multiply[c, x], -1]]]]]], Int[Multiply[Acoth[Multiply[c, x]], Power[x, -1]], x]], Int[Multiply[Log[Multiply[-1, Power[c, 2], Power[x, 2]]], Acoth[Multiply[c, x]], Power[x, -1]], x], Multiply[-1, Star[Multiply[1, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[-1, 1, Power[Multiply[c, x], -1]]]], 2], Power[x, -1]], x]]], Star[Multiply[1, Power[2, -1]], Int[Multiply[Power[Log[Add[1, Multiply[1, Power[Multiply[c, x], -1]]]], 2], Power[x, -1]], x]]]
```
