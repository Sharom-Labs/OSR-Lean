# Chapter05.Section05_05_01.ProofsRules021To032OfQuadraticBinomialPowerBySubstitution: 5.5.1 u (a+b arcsec(c x))^n

File: `OSR/Rubi/Chapter05/Section05_05_01/ProofsRules021To032OfQuadraticBinomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 5.5.1 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #15, `OSR.Rubi.rubi05_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #15, `OSR.Rubi.rubi05_05_01Rule015QuadraticBinomialPowerTimesLinearInArcsecByParts_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules015To016AndUnreleasedRules031To032OfQuadraticBinomialPowerByParts` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #24, `OSR.Rubi.rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #24, `OSR.Rubi.rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Multiply[2, Add[p, 1]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #32 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #24, `OSR.Rubi.rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #24, `OSR.Rubi.rubi05_05_01Rule024XTimesQuadraticBinomialPowerTimesLinearInArccscReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acsc[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #23, `OSR.Rubi.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 5.5.1 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution`. Current proof: `OSR.Rubi.rubi05_05_01Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex`.
- Review: `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #23, `OSR.Rubi.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.62).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d., Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asec[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[n, 0], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]], Not[And[GtQ[e, 0], LtQ[d, 0]]]}
result:     Star[Multiply[-1, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[x, Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]]], -1]], Subst[Int[Multiply[Power[Add[e, Multiply[d, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[x, Power[c, -1]]]]], n], Power[Power[x, Add[m, Multiply[2, Add[p, 1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
