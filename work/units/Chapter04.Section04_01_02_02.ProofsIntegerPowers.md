# Chapter04.Section04_01_02_02.ProofsIntegerPowers: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsIntegerPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.1.2.2 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[Multiply[p, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #49, `OSR.Rubi.rubi04_01_02_02Rule049CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules049To050OfSinPowerAndPowerOfLinearInSin` (similarity 0.71).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[Multiply[p, Power[2, -1]]]}
result:     Star[Multiply[1, Power[Multiply[Power[a, Multiply[p, Power[2, -1]]], Power[c, Multiply[p, Power[2, -1]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[p, Power[2, -1]]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[p, Power[2, -1]]]]], x]]
```

### 4.1.2.2 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule009CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[Multiply[p, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #49, `OSR.Rubi.rubi04_01_02_02Rule049CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules049To050OfSinPowerAndPowerOfLinearInSin` (similarity 0.71).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[Multiply[p, Power[2, -1]]]}
result:     Star[Multiply[1, Power[Multiply[Power[a, Multiply[p, Power[2, -1]]], Power[c, Multiply[p, Power[2, -1]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[p, Power[2, -1]]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[p, Power[2, -1]]]]], x]]
```

### 4.1.2.2 #40 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[Multiply[p, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.57).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], p_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[m, n, Multiply[p, Power[2, -1]]], Or[And[And[GtQ[m, 0], GtQ[p, 0]], LtQ[Add[Multiply[-1, m], Multiply[-1, p]], n, -1]], And[And[GtQ[m, 2], LtQ[p, 0]], GtQ[Add[m, Multiply[p, Power[2, -1]]], 0]]]}
result:     Star[Multiply[1, Power[Power[a, p], -1]], Int[ExpandTrig[Multiply[Power[Multiply[d, sin[Add[e, Multiply[f, x]]]], n], Power[Add[a, Multiply[-1, b, sin[Add[e, Multiply[f, x]]]]], Multiply[p, Power[2, -1]]], Power[Add[a, Multiply[b, sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[p, Power[2, -1]]]]], x], x]]
```

### 4.1.2.2 #40 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_02Rule040CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[Multiply[p, Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The other parameters are not examined.
- Closest exact range: 4.1.2.2 #42, `OSR.Rubi.rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules042To044OfSinPowerAndPowerOfLinearInSinByRewriting` (similarity 0.57).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], p_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegersQ[m, n, Multiply[p, Power[2, -1]]], Or[And[And[GtQ[m, 0], GtQ[p, 0]], LtQ[Add[Multiply[-1, m], Multiply[-1, p]], n, -1]], And[And[GtQ[m, 2], LtQ[p, 0]], GtQ[Add[m, Multiply[p, Power[2, -1]]], 0]]]}
result:     Star[Multiply[1, Power[Power[a, p], -1]], Int[ExpandTrig[Multiply[Power[Multiply[d, sin[Add[e, Multiply[f, x]]]], n], Power[Add[a, Multiply[-1, b, sin[Add[e, Multiply[f, x]]]]], Multiply[p, Power[2, -1]]], Power[Add[a, Multiply[b, sin[Add[e, Multiply[f, x]]]]], Add[m, Multiply[p, Power[2, -1]]]]], x], x]]
```
