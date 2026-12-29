# Chapter04.Section04_01_02_02.ProofsBalancedSineRewritesAtIntegralOrders: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsBalancedSineRewritesAtIntegralOrders.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 4.1.2.2 #43 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The balanced trigonometric identity gives the written power shift for every integral m.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, g, n, p}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], ILtQ[m, 0]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```

### 4.1.2.2 #43 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The balanced trigonometric identity gives the written power shift for every integral m.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, g, n, p}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], ILtQ[m, 0]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```

### 4.1.2.2 #85 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The balanced trigonometric identity gives the written power shift for every integral m.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], Or[EqQ[Add[Multiply[2, m], p], 0], And[GtQ[Add[Multiply[2, m], p], 0], LtQ[p, -1]]]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```

### 4.1.2.2 #85 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The balanced trigonometric identity gives the written power shift for every integral m.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], Or[EqQ[Add[Multiply[2, m], p], 0], And[GtQ[Add[Multiply[2, m], p], 0], LtQ[p, -1]]]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```

### 4.1.2.2 #44 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The balanced trigonometric identity gives the written power shift for every integral m.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, g, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], RationalQ[p], Or[EqQ[Add[Multiply[2, m], p], 0], And[GtQ[Add[Multiply[2, m], p], 0], LtQ[p, -1]]]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```

### 4.1.2.2 #44 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The balanced trigonometric identity gives the written power shift for every integral m.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, g, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], RationalQ[p], Or[EqQ[Add[Multiply[2, m], p], 0], And[GtQ[Add[Multiply[2, m], p], 0], LtQ[p, -1]]]}
result:     Star[Power[Multiply[a, Power[g, -1]], Multiply[2, m]], Int[Multiply[Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[Multiply[2, m], p]], Power[Multiply[d, Sin[Add[e, Multiply[f, x]]]], n], Power[Power[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], m], -1]], x]]
```
