# Chapter04.Section04_05_02_01.ProofsNestedPower: 4.5.2.1 (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_01/ProofsNestedPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.5.2.1 #47 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting`. Current proof: `OSR.Rubi.rubi04_05_02_01Rule047PowerOfLinearInSecTimesSecPowerRewriting_holds_complex`.
- Review: `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.2.1 #37, `OSR.Rubi.rubi04_05_02_01Rule037OneOverTwoSqrtsOfLinearInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules027To046` (similarity 0.47).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., sec[Add[e., Multiply[f., x_]]]]], m.], Power[Multiply[c., Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], p_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[c, IntPart[n]], Power[Multiply[c, Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], p]], FracPart[n]], Power[Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[p, FracPart[n]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sec[Add[e, Multiply[f, x]]]]], m], Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[n, p]]], x]]
```
