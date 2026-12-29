# Chapter05.Section05_03_04.ProofsRules027To095OfPowerOfLinearInArctanByRewriting: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules027To095OfPowerOfLinearInArctanByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.3.4 #95 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Multiply[x, Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]]], -1]], x]]
```

### 5.3.4 #95 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi05_03_04Rule095PowerOfLinearInArctanOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Multiply[x_, Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Multiply[x, Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]]], -1]], x]]
```

### 5.3.4 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], -1]], x]]
```

### 5.3.4 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi05_03_04Rule027PowerOfLinearInArctanOverSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[p, 0], Not[GtQ[d, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Power[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], -1]], x]]
```
