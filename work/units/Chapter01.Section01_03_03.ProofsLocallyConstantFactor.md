# Chapter01.Section01_03_03.ProofsLocallyConstantFactor: 1.3.3 P(x)^p

File: `OSR/Rubi/Chapter01/Section01_03_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.3.3 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_03_03Rule021PowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_complex`.
- Review: `NeQ[Add[s, Multiply[-1, r]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #141, `OSR.Rubi.rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[Multiply[a., Power[x_, r.]], Multiply[b., Power[x_, s.]]], p_], Fx.], x_symbol]
Rubi tests: {FreeQ[{a, b, p, r, s}, x], Not[IntegerQ[p]], PosQ[Add[s, Multiply[-1, r]]], Not[And[EqQ[p, 1], EqQ[Fx, 1]]]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[x, r]], Multiply[b, Power[x, s]]], p], Power[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], p]], -1]], Int[Multiply[Power[x, Multiply[p, r]], Power[Add[a, Multiply[b, Power[x, Add[s, Multiply[-1, r]]]]], p], Fx], x]]
```
