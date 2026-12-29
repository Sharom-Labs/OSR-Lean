# Chapter05.Section05_05_01.ProofsRules017To030OfQuadraticBinomialPowerBySubstitution: 5.5.1 u (a+b arcsec(c x))^n

File: `OSR/Rubi/Chapter05/Section05_05_01/ProofsRules017To030OfQuadraticBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 5.5.1 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #16, `OSR.Rubi.rubi05_05_01Rule016QuadraticBinomialPowerTimesLinearInArccscByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #16, `OSR.Rubi.rubi05_05_01Rule016QuadraticBinomialPowerTimesLinearInArccscByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #15, `OSR.Rubi.rubi05_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.6).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `GtQ[e, 0]`; `LtQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #15, `OSR.Rubi.rubi05_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.6).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], GtQ[e, 0], LtQ[d, 0]}
result:     Star[Multiply[-1, Sqrt[Power[x, 2]], Power[x, -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #31, `OSR.Rubi.rubi05_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #31, `OSR.Rubi.rubi05_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #32, `OSR.Rubi.rubi05_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccscByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #32, `OSR.Rubi.rubi05_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccscByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #31, `OSR.Rubi.rubi05_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[m], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #31, `OSR.Rubi.rubi05_05_01UnreleasedRule031QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[m], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #28 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #32, `OSR.Rubi.rubi05_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccscByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[m], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #32, `OSR.Rubi.rubi05_05_01UnreleasedRule032QuadraticBinomialPowerTimesLinearInArccscByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], IntegerQ[m], IntegerQ[p]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
