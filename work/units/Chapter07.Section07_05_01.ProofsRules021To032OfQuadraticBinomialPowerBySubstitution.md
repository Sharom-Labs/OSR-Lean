# Chapter07.Section07_05_01.ProofsRules021To032OfQuadraticBinomialPowerBySubstitution: 7.5.1 u (a+b arcsech(c x))^n

File: `OSR/Rubi/Chapter07/Section07_05_01/ProofsRules021To032OfQuadraticBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.5.1 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #24, `OSR.Rubi.rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #24, `OSR.Rubi.rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #24, `OSR.Rubi.rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #24, `OSR.Rubi.rubi07_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccschReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #21 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.55).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #31 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.55).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #22 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #32 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.53).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
