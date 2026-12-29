# Chapter05.Section05_03_04.ProofsRules019To020InClosedForm: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules019To020InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.4 #19 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanClosedForm_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #140, `OSR.Rubi.rubi05_03_04Rule140ArctanOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules045To143ByExpansion` (similarity 0.43).

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Atan[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Atan[Multiply[c, x]]]], x]], Power[Multiply[b, c, d], -1]]
```

### 5.3.4 #20 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccotClosedForm`. Current proof: `OSR.Rubi.rubi05_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccotClosedForm_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #6, `OSR.Rubi.rubi05_03_04Rule006XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.43).

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Add[a., Multiply[b., Acot[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Multiply[-1, Log[RemoveContent[Add[a, Multiply[b, Acot[Multiply[c, x]]]], x]], Power[Multiply[b, c, d], -1]]
```
