# Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech: 7.5.1 u (a+b arcsech(c x))^n

File: `OSR/Rubi/Chapter07/Section07_05_01/ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.5.1 #33 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule033FunctionTimesLinearInArcsechByParts`. Current proof: `OSR.Rubi.rubi07_05_01Rule033FunctionTimesLinearInArcsechByParts_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_05_01.StatedRules015To034AndUnreleasedRules031To036.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.7).

```
pattern:    Int[Multiply[u_, Add[a., Multiply[b., Asech[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x]}
result:     With[{Set[v, IntHide[u, x]]}, Condition[Add[Star[Add[a, Multiply[b, Asech[Multiply[c, x]]]], v], Star[Multiply[b, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[c, x, Sqrt[Add[-1, Multiply[1, Power[Multiply[c, x], -1]]]], Sqrt[Add[1, Multiply[1, Power[Multiply[c, x], -1]]]]], -1]], Int[SimplifyIntegrand[Multiply[v, Power[Multiply[x, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]]], -1]], x], x]]], InverseFunctionFreeQ[v, x]]]
```

### 7.5.1 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule033FunctionTimesLinearInArcsechByParts`. Current proof: `OSR.Rubi.rubi07_05_01Rule033FunctionTimesLinearInArcsechByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_05_01.StatedRules015To034AndUnreleasedRules031To036.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.7).

```
pattern:    Int[Multiply[u_, Add[a., Multiply[b., Asech[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x]}
result:     With[{Set[v, IntHide[u, x]]}, Condition[Add[Star[Add[a, Multiply[b, Asech[Multiply[c, x]]]], v], Star[Multiply[b, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[c, x, Sqrt[Add[-1, Multiply[1, Power[Multiply[c, x], -1]]]], Sqrt[Add[1, Multiply[1, Power[Multiply[c, x], -1]]]]], -1]], Int[SimplifyIntegrand[Multiply[v, Power[Multiply[x, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]]], -1]], x], x]]], InverseFunctionFreeQ[v, x]]]
```

### 7.5.1 #35 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi07_05_01UnreleasedRule035FunctionTimesLinearInArcsechByParts`. Current proof: `OSR.Rubi.rubi07_05_01UnreleasedRule035FunctionTimesLinearInArcsechByParts_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_05_01.StatedRules015To034AndUnreleasedRules031To036.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #31, `OSR.Rubi.rubi07_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.7).

```
pattern:    Int[Multiply[u_, Add[a., Multiply[b., Asech[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x]}
result:     With[{Set[v, IntHide[u, x]]}, Condition[Add[Dist[Add[a, Multiply[b, Asech[Multiply[c, x]]]], v, x], Multiply[b, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[c, x, Sqrt[Add[-1, Multiply[1, Power[Multiply[c, x], -1]]]], Sqrt[Add[1, Multiply[1, Power[Multiply[c, x], -1]]]]], -1], Int[SimplifyIntegrand[Multiply[v, Power[Multiply[x, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]]], -1]], x], x]]], InverseFunctionFreeQ[v, x]]]
```

### 7.5.1 #35 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01UnreleasedRule035FunctionTimesLinearInArcsechByParts`. Current proof: `OSR.Rubi.rubi07_05_01UnreleasedRule035FunctionTimesLinearInArcsechByParts_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_05_01.StatedRules015To034AndUnreleasedRules031To036.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #31, `OSR.Rubi.rubi07_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.7).

```
pattern:    Int[Multiply[u_, Add[a., Multiply[b., Asech[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x]}
result:     With[{Set[v, IntHide[u, x]]}, Condition[Add[Dist[Add[a, Multiply[b, Asech[Multiply[c, x]]]], v, x], Multiply[b, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Multiply[c, x, Sqrt[Add[-1, Multiply[1, Power[Multiply[c, x], -1]]]], Sqrt[Add[1, Multiply[1, Power[Multiply[c, x], -1]]]]], -1], Int[SimplifyIntegrand[Multiply[v, Power[Multiply[x, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]]], -1]], x], x]]], InverseFunctionFreeQ[v, x]]]
```
