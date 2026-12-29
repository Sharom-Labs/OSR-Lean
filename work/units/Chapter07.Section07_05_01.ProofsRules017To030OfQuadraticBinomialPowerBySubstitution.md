# Chapter07.Section07_05_01.ProofsRules017To030OfQuadraticBinomialPowerBySubstitution: 7.5.1 u (a+b arcsech(c x))^n

File: `OSR/Rubi/Chapter07/Section07_05_01/ProofsRules017To030OfQuadraticBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

16 open tasks, easiest first.
### 7.5.1 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #16, `OSR.Rubi.rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #32, `OSR.Rubi.rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegersQ[m, p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #16, `OSR.Rubi.rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #32, `OSR.Rubi.rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.6).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #16, `OSR.Rubi.rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #16, `OSR.Rubi.rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.58).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #32, `OSR.Rubi.rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.58).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegersQ[m, p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #32, `OSR.Rubi.rubi07_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccschByParts_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules016To024AndUnreleasedRule032OfLinearInArccschAndQuadraticBinomialPowerByParts` (similarity 0.57).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #27 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #12, `OSR.Rubi.rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.53).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegersQ[m, p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #17 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #12, `OSR.Rubi.rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.52).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #28 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #12, `OSR.Rubi.rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.5).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegersQ[m, p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #18 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #12, `OSR.Rubi.rubi07_05_01Rule012LinearPowerTimesLinearInArcsechReduction_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.49).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #19 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.49).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #29 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.49).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asech[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #20 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.47).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.5.1 #30 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution`. Current proof: `OSR.Rubi.rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.1 #15, `OSR.Rubi.rubi07_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsechByParts_holds_real` in `OSR.Rubi.Chapter07.Section07_05_01.ProofsRules001To033AndUnreleasedRules031To035OfLinearInArcsech` (similarity 0.47).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsch[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[e, Multiply[-1, Power[c, 2], d]], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
