# Chapter05.Section05_03_04.ProofsRule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.4 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For c = 0 the result has no value. For b = 0 the formula holds also for other e.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.59).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Add[Multiply[b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Atan[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
```

### 5.3.4 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For c = 0 the result has no value. For b = 0 the formula holds also for other e.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.59).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Add[Multiply[b, Power[Multiply[c, d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[x, Add[a, Multiply[b, Atan[Multiply[c, x]]]], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]]]
```
