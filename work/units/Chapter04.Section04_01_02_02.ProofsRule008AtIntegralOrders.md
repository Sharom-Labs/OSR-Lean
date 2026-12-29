# Chapter04.Section04_01_02_02.ProofsRule008AtIntegralOrders: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsRule008AtIntegralOrders.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.2.2 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Integer shifts of the two powers prove the rewrite on both domains.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], Not[And[IntegerQ[n], LtQ[Power[n, 2], Power[m, 2]]]]}
result:     Star[Multiply[Power[a, m], Power[c, m], Power[Power[g, Multiply[2, m]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]]], x]]
```

### 4.1.2.2 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Integer shifts of the two powers prove the rewrite on both domains.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], Not[And[IntegerQ[n], LtQ[Power[n, 2], Power[m, 2]]]]}
result:     Star[Multiply[Power[a, m], Power[c, m], Power[Power[g, Multiply[2, m]], -1]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]]], x]]
```
