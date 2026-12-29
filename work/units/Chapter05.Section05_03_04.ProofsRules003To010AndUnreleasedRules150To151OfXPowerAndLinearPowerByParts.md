# Chapter05.Section05_03_04.ProofsRules003To010AndUnreleasedRules150To151OfXPowerAndLinearPowerByParts: 5.3.4 u (a+b arctan(c x))^p

File: `OSR/Rubi/Chapter05/Section05_03_04/ProofsRules003To010AndUnreleasedRules150To151OfXPowerAndLinearPowerByParts.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.4 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #1, `OSR.Rubi.rubi05_03_04Rule001XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atan[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], p], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[d, -1]], Multiply[-1, Star[Multiply[b, c, p, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Atan[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 5.3.4 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction`. Current proof: `OSR.Rubi.rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.4 #2, `OSR.Rubi.rubi05_03_04Rule002XPowerTimesPowerOfLinearInArccotOverLinearExpansion_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_04.ProofsRules001To126ByExpansion` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acot[Multiply[c., x_]]]], p.], Power[Multiply[x_, Add[d_, Multiply[e., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]}
result:     Add[Multiply[Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], p], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[d, -1]], Star[Multiply[b, c, p, Power[d, -1]], Int[Multiply[Power[Add[a, Multiply[b, Acot[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Log[Add[2, Multiply[-1, 2, Power[Add[1, Multiply[e, x, Power[d, -1]]], -1]]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]
```
