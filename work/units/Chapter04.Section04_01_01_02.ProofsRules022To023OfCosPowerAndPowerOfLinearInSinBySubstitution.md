# Chapter04.Section04_01_01_02.ProofsRules022To023OfCosPowerAndPowerOfLinearInSinBySubstitution: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsRules022To023OfCosPowerAndPowerOfLinearInSinBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.1.2 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_real`.
- Review: `EqQ[p, 1]`; `NeQ[Multiply[b, f, Add[m, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g, p}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m]}
result:     Star[Multiply[Power[a, m], Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, 1]], Power[Multiply[f, g, Power[Add[1, Sin[Add[e, Multiply[f, x]]]], Multiply[Add[p, 1], Power[2, -1]]], Power[Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Multiply[Add[p, 1], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Add[1, Multiply[b, Power[a, -1], x]], Add[m, Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[1, Multiply[-1, b, Power[a, -1], x]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], x], x, Sin[Add[e, Multiply[f, x]]]]]
```

### 4.1.1.2 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_complex`.
- Review: `EqQ[p, 1]`; `NeQ[Multiply[b, f, Add[m, 1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g, p}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m]}
result:     Star[Multiply[Power[a, m], Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, 1]], Power[Multiply[f, g, Power[Add[1, Sin[Add[e, Multiply[f, x]]]], Multiply[Add[p, 1], Power[2, -1]]], Power[Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Multiply[Add[p, 1], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Add[1, Multiply[b, Power[a, -1], x]], Add[m, Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[1, Multiply[-1, b, Power[a, -1], x]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], x], x, Sin[Add[e, Multiply[f, x]]]]]
```
