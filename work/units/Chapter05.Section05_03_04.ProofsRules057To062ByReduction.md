# Chapter05.Section05_03_04.ProofsRules057To062ByReduction: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules057To062ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.4 #57 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0]}
result:     Add[Multiply[-1, ImaginaryI, Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, d], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Add[ImaginaryI, Multiply[-1, c, x]], -1]], x]]]]
```

### 5.3.4 #58 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0]}
result:     Add[Multiply[ImaginaryI, Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[c, d], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Add[ImaginaryI, Multiply[-1, c, x]], -1]], x]]]]
```

### 5.3.4 #61 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[p, 0]}
result:     Add[Multiply[-1, ImaginaryI, Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, d, Add[p, 1]], -1]], Star[Multiply[ImaginaryI, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Multiply[x, Add[ImaginaryI, Multiply[c, x]]], -1]], x]]]
```

### 5.3.4 #62 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[p, 0]}
result:     Add[Multiply[ImaginaryI, Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], Add[p, 1]], Power[Multiply[b, d, Add[p, 1]], -1]], Star[Multiply[ImaginaryI, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Power[Multiply[x, Add[ImaginaryI, Multiply[c, x]]], -1]], x]]]
```
