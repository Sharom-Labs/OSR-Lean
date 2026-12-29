# Chapter07.Section07_02_05.ProofsRules005To027AndUnreleasedRules023To029OfLinearInArccoshAndPolynomialByParts: 7.2.5 u (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_05/ProofsRules005To027AndUnreleasedRules023To029OfLinearInArccoshAndPolynomialByParts.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 7.2.5 #24 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts`. Current proof: `OSR.Rubi.rubi07_02_05UnreleasedRule024PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #31, `OSR.Rubi.rubi07_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.75).

```
pattern:    Int[Multiply[Px_, Power[Add[d., Multiply[e., x_]], m.], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], PolyQ[Px, x]}
result:     With[{Set[u, IntHide[Multiply[Px, Power[Add[d, Multiply[e, x]], m]], x]]}, Add[Dist[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], u, x], Multiply[-1, b, c, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Sqrt[Add[1, Multiply[c, x]]]], -1], Int[SimplifyIntegrand[Multiply[u, Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x], x]]]]
```

### 7.2.5 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts`. Current proof: `OSR.Rubi.rubi07_02_05Rule008PolynomialTimesLinearPowerTimesLinearInArccoshByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.74).

```
pattern:    Int[Multiply[Px_, Power[Add[d., Multiply[e., x_]], m.], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], PolyQ[Px, x]}
result:     With[{Set[u, IntHide[Multiply[Px, Power[Add[d, Multiply[e, x]], m]], x]]}, Add[Star[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], u], Multiply[-1, Star[Multiply[b, c, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Sqrt[Add[1, Multiply[c, x]]]], -1]], Int[SimplifyIntegrand[Multiply[u, Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x], x]]]]]
```

### 7.2.5 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts`. Current proof: `OSR.Rubi.rubi07_02_05Rule027FunctionTimesLinearInArccoshByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #46, `OSR.Rubi.rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (similarity 0.67).

```
pattern:    Int[Multiply[u_, Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x]}
result:     With[{Set[v, IntHide[u, x]]}, Condition[Add[Star[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], v], Multiply[-1, Star[Multiply[b, c, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Sqrt[Add[1, Multiply[c, x]]]], -1]], Int[SimplifyIntegrand[Multiply[v, Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x], x]]]], InverseFunctionFreeQ[v, x]]]
```

### 7.2.5 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts`. Current proof: `OSR.Rubi.rubi07_02_05Rule005PolynomialTimesLinearInArccoshByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #46, `OSR.Rubi.rubi01_01_03_02Rule046XOverSqrtCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (similarity 0.67).

```
pattern:    Int[Multiply[Px_, Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Px, x]}
result:     With[{Set[u, IntHide[ExpandExpression[Px, x], x]]}, Add[Star[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], u], Multiply[-1, Star[Multiply[b, c, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Sqrt[Add[1, Multiply[c, x]]]], -1]], Int[SimplifyIntegrand[Multiply[u, Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x], x]]]]]
```

### 7.2.5 #23 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts`. Current proof: `OSR.Rubi.rubi07_02_05UnreleasedRule023PolynomialTimesLinearInArccoshByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #31, `OSR.Rubi.rubi07_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.64).

```
pattern:    Int[Multiply[Px_, Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], PolyQ[Px, x]}
result:     With[{Set[u, IntHide[ExpandExpression[Px, x], x]]}, Add[Dist[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], u, x], Multiply[-1, b, c, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Sqrt[Add[1, Multiply[c, x]]]], -1], Int[SimplifyIntegrand[Multiply[u, Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x], x]]]]
```

### 7.2.5 #29 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts`. Current proof: `OSR.Rubi.rubi07_02_05UnreleasedRule029FunctionTimesLinearInArccoshByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #31, `OSR.Rubi.rubi07_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.64).

```
pattern:    Int[Multiply[u_, Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x]}
result:     With[{Set[v, IntHide[u, x]]}, Condition[Add[Dist[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], v, x], Multiply[-1, b, c, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Sqrt[Add[1, Multiply[c, x]]]], -1], Int[SimplifyIntegrand[Multiply[v, Power[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], -1]], x], x]]], InverseFunctionFreeQ[v, x]]]
```
