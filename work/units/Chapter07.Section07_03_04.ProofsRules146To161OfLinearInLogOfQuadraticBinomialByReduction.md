# Chapter07.Section07_03_04.ProofsRules146To161OfLinearInLogOfQuadraticBinomialByReduction: 7.3.4 u (a+b arctanh(c x))^p

File: `OSR/Rubi/Chapter07/Section07_03_04/ProofsRules146To161OfLinearInLogOfQuadraticBinomialByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 7.3.4 #147 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_real`.
- Review: `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #46, `OSR.Rubi.rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.69).

```
pattern:    Int[Multiply[Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     Add[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]]], Multiply[-1, Star[Multiply[2, e, g], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c], Int[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #147 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_complex`.
- Review: `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #46, `OSR.Rubi.rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.69).

```
pattern:    Int[Multiply[Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     Add[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]]], Multiply[-1, Star[Multiply[2, e, g], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c], Int[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #146 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_real`.
- Review: `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #46, `OSR.Rubi.rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.66).

```
pattern:    Int[Multiply[Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     Add[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]]], Multiply[-1, Star[Multiply[2, e, g], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c], Int[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #146 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_complex`.
- Review: `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #46, `OSR.Rubi.rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.66).

```
pattern:    Int[Multiply[Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     Add[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]]], Multiply[-1, Star[Multiply[2, e, g], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c], Int[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #161 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.66).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[x_, Add[d., Multiply[e., Log[Add[f_, Multiply[g., Power[x_, 2]]]]]], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], 2]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Multiply[Add[f, Multiply[g, Power[x, 2]]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], Power[Multiply[2, g], -1]], Multiply[-1, e, Power[x, 2], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], Power[2, -1]], Star[Multiply[b, Power[c, -1]], Int[Multiply[Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]]], x]], Star[Multiply[b, c, e], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.3.4 #161 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.66).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[x_, Add[d., Multiply[e., Log[Add[f_, Multiply[g., Power[x_, 2]]]]]], Power[Add[a., Multiply[b., Acoth[Multiply[c., x_]]]], 2]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Multiply[Add[f, Multiply[g, Power[x, 2]]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], Power[Multiply[2, g], -1]], Multiply[-1, e, Power[x, 2], Power[Add[a, Multiply[b, Acoth[Multiply[c, x]]]], 2], Power[2, -1]], Star[Multiply[b, Power[c, -1]], Int[Multiply[Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]]], x]], Star[Multiply[b, c, e], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.3.4 #155 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[2, e, g, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 2]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #155 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Acoth[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[2, e, g, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 2]], Add[a, Multiply[b, Acoth[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #160 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[x_, Add[d., Multiply[e., Log[Add[f_, Multiply[g., Power[x_, 2]]]]]], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], 2]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Multiply[Add[f, Multiply[g, Power[x, 2]]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], 2], Power[Multiply[2, g], -1]], Multiply[-1, e, Power[x, 2], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], 2], Power[2, -1]], Star[Multiply[b, Power[c, -1]], Int[Multiply[Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]]], x]], Star[Multiply[b, c, e], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.3.4 #160 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], f], g], 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[x_, Add[d., Multiply[e., Log[Add[f_, Multiply[g., Power[x_, 2]]]]]], Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], 2]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], f], g], 0]}
result:     Add[Multiply[Add[f, Multiply[g, Power[x, 2]]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], 2], Power[Multiply[2, g], -1]], Multiply[-1, e, Power[x, 2], Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], 2], Power[2, -1]], Star[Multiply[b, Power[c, -1]], Int[Multiply[Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]]], x]], Star[Multiply[b, c, e], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 7.3.4 #154 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.58).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[2, e, g, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 2]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.3.4 #154 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction`. Current proof: `OSR.Rubi.rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.58).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Atanh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[2, e, g, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 2]], Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```
