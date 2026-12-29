# Chapter05.Section05_03_04.ProofsRules127To161OfLinearInLogOfQuadraticBinomialByReduction: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules127To161OfLinearInLogOfQuadraticBinomialByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 5.3.4 #127 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Log[Add[f_, Multiply[g., x_]]], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], IGtQ[p, 0], EqQ[e, Multiply[Power[c, 2], d]], EqQ[Add[Multiply[Power[c, 2], Power[f, 2]], Power[g, 2]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Add[p, 1]], Log[Add[f, Multiply[g, x]]], Power[Multiply[b, c, d, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[g, Power[Multiply[b, c, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Add[p, 1]], Power[Add[f, Multiply[g, x]], -1]], x]]]]
```

### 5.3.4 #147 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_complex`.
- Review: `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #46, `OSR.Rubi.rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.7).

```
pattern:    Int[Multiply[Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Acot[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     Add[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acot[Multiply[c, x]]]]], Multiply[-1, Star[Multiply[2, e, g], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Acot[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Star[Multiply[b, c], Int[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 5.3.4 #146 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_complex`.
- Review: `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.69).

```
pattern:    Int[Multiply[Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Atan[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x]}
result:     Add[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atan[Multiply[c, x]]]]], Multiply[-1, Star[Multiply[2, e, g], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Atan[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c], Int[Multiply[x, Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #155 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Acot[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acot[Multiply[c, x]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[2, e, g, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 2]], Add[a, Multiply[b, Acot[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Star[Multiply[b, c, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]
```

### 5.3.4 #154 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `Or[NeQ[g, 0], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Add[d., Multiply[e., Log[Add[f., Multiply[g., Power[x_, 2]]]]]], Add[a., Multiply[b., Atan[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Atan[Multiply[c, x]]]], Power[Add[m, 1], -1]], Multiply[-1, Star[Multiply[2, e, g, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 2]], Add[a, Multiply[b, Atan[Multiply[c, x]]]], Power[Add[f, Multiply[g, Power[x, 2]]], -1]], x]]], Multiply[-1, Star[Multiply[b, c, Power[Add[m, 1], -1]], Int[Multiply[Power[x, Add[m, 1]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #161 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccotReduction_holds_complex`.
- Review: `EqQ[g, Multiply[Power[c, 2], f]]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[x_, Add[d., Multiply[e., Log[Add[f_, Multiply[g., Power[x_, 2]]]]]], Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], 2]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[g, Multiply[Power[c, 2], f]]}
result:     Add[Multiply[Add[f, Multiply[g, Power[x, 2]]], Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], 2], Power[Multiply[2, g], -1]], Multiply[-1, e, Power[x, 2], Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], 2], Power[2, -1]], Star[Multiply[b, Power[c, -1]], Int[Multiply[Add[d, Multiply[e, Log[Add[f, Multiply[g, Power[x, 2]]]]]], Add[a, Multiply[b, Acot[Multiply[c, x]]]]], x]], Multiply[-1, Star[Multiply[b, c, e], Int[Multiply[Power[x, 2], Add[a, Multiply[b, Acot[Multiply[c, x]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```
