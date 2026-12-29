# Chapter07.Section07_03_02.ProofsRules003To004OfXByReduction: 7.3.2 (d x)^m (a+b arctanh(c x^n))^p

File: `OSR/Rubi/Chapter07/Section07_03_02/ProofsRules003To004OfXByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 7.3.2 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction`. Current proof: `OSR.Rubi.rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.2 #4, `OSR.Rubi.rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_02.ProofsRules003To004OfXByReduction` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Atanh[Multiply[c., x_]]]], p_], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1]}
result:     Add[Multiply[2, Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], p], Atanh[Add[1, Multiply[-1, 2, Power[Add[1, Multiply[-1, c, x]], -1]]]]], Multiply[-1, Star[Multiply[2, b, c, p], Int[Multiply[Power[Add[a, Multiply[b, Atanh[Multiply[c, x]]]], Add[p, Multiply[-1, 1]]], Atanh[Add[1, Multiply[-1, 2, Power[Add[1, Multiply[-1, c, x]], -1]]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], -1]], x]]]]
```
