# Chapter05.Section05_03_01.ProofsRules003To004ByRewriting: 5.3.1 (a+b arctan(c x^n))^p

File: `OSR/Rubi/Chapter05/Section05_03_01/ProofsRules003To004ByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.3.1 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting`. Current proof: `OSR.Rubi.rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, -2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.1 #4, `OSR.Rubi.rubi07_03_01Rule004PowerOfLinearInArccothOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_01.ProofsRules003To006ByRewriting` (similarity 0.94).

```
pattern:    Int[Power[Add[a., Multiply[b., Acot[Multiply[c., Power[x_, n_]]]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, Power[x, Multiply[-1, n]], Power[c, -1]]]], Power[2, -1]]], p], x], x]
```

### 5.3.1 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting`. Current proof: `OSR.Rubi.rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting_holds_complex`.
- Review: `Or[NeQ[n, 0], GtQ[Add[1, Power[c, 2]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.1 #3, `OSR.Rubi.rubi07_03_01Rule003PowerOfLinearInArctanhOfXPowerRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_01.ProofsRules003To006ByRewriting` (similarity 0.93).

```
pattern:    Int[Power[Add[a., Multiply[b., Atan[Multiply[c., Power[x_, n_]]]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[p, 1], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Power[Add[a, Multiply[ImaginaryI, b, Log[Add[1, Multiply[-1, ImaginaryI, c, Power[x, n]]]], Power[2, -1]], Multiply[-1, ImaginaryI, b, Log[Add[1, Multiply[ImaginaryI, c, Power[x, n]]]], Power[2, -1]]], p], x], x]
```
