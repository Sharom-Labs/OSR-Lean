# Chapter04.Section04_01_01_02.ProofsBalancedSineSubstitutionWithRealPowers: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsBalancedSineSubstitutionWithRealPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.1.2 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitutionWithRealPowerDomains_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[f, 0]`; `Or[GtQ[a, 0], IntegerQ[Multiply[Add[p, 1], Power[2, -1]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The real formula is proved on the displayed power domains.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g, m, p}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[a, 2], Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, 1]], Power[Multiply[f, g, Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Multiply[Add[p, 1], Power[2, -1]]], Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], Multiply[Add[p, 1], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], Add[m, Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[-1, b, x]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], x], x, Sin[Add[e, Multiply[f, x]]]]]
```
