# Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesByRotation: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsWithPrincipalValuesByRotation.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

17 open tasks, easiest first.
### 1.1.3.1 #8 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule008OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Star[Multiply[r, Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[r, Multiply[s, x]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]]]]]
```

### 1.1.3.1 #8 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule008OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Star[Multiply[r, Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[r, Multiply[s, x]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]]]]]
```

### 1.1.3.1 #9 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule009OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Star[Multiply[r, Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[r, Multiply[-1, s, x]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]]]]]
```

### 1.1.3.1 #9 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule009OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Star[Multiply[r, Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[r, Multiply[-1, s, x]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]]]]]
```

### 1.1.3.1 #67 (later list), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Multiply[r, Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[r, Multiply[s, x]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}], x]]]]
```

### 1.1.3.1 #67 (later list), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Multiply[r, Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[r, Multiply[s, x]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}], x]]]]
```

### 1.1.3.1 #68 (later list), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Multiply[r, Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[r, Multiply[-1, s, x]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}], x]]]]
```

### 1.1.3.1 #68 (later list), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 3]], Power[2, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Add[Multiply[r, Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[r, Multiply[-1, s, x]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}], x]]]]
```

### 1.1.3.1 #11 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule011OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Star[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[-1, Power[s, 2], Power[x, 2]]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}]]]]]
```

### 1.1.3.1 #11 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule011OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Star[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[-1, Power[s, 2], Power[x, 2]]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}]]]]]
```

### 1.1.3.1 #70 (later list), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[-1, Power[s, 2], Power[x, 2]]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}], x]]]]
```

### 1.1.3.1 #70 (later list), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], NegQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[-1, a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[-1, a, Power[b, -1]], n]]], k, u}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[2, k, Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[-1, Power[s, 2], Power[x, 2]]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}], x]]]]
```

### 1.1.3.1 #10 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule010OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u, v}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Star[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}]]]]]
```

### 1.1.3.1 #10 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule010OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u, v}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Star[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1]], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Star[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}]]]]]
```

### 1.1.3.1 #69 (later list), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u, v}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}], x]]]]
```

### 1.1.3.1 #69 (later list), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -2], Power[4, -1]]]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for b = 0 and s = 0, where the condition on r and s has no value.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]], 0], PosQ[Multiply[a, Power[b, -1]]]}
result:     Module[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], n]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], n]]], k, u, v}, CompoundExpression[Set[u, Add[Int[Multiply[Add[r, Multiply[-1, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[-1, 2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x], Int[Multiply[Add[r, Multiply[s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x]], Power[Add[Power[r, 2], Multiply[2, r, s, Cos[Multiply[Add[Multiply[2, k], Multiply[-1, 1]], Pi, Power[n, -1]]], x], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]]], Add[Multiply[2, Power[r, 2], Power[Multiply[a, n], -1], Int[Multiply[1, Power[Add[Power[r, 2], Multiply[Power[s, 2], Power[x, 2]]], -1]], x]], Dist[Multiply[2, r, Power[Multiply[a, n], -1]], Sum[u, {k, 1, Multiply[Add[n, Multiply[-1, 2]], Power[4, -1]]}], x]]]]
```

### 1.1.3.1 #24 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule024OneOverSqrtQuarticBinomialClosedForm_holds_complex`.
- Review: `NeQ[Rt[Multiply[-1, b, Power[a, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.3.1 #13, `OSR.Rubi.rubi01_01_03_01Rule013OneOverQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (similarity 0.43).

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], NegQ[Multiply[b, Power[a, -1]]], GtQ[a, 0]}
result:     Multiply[1, Power[Multiply[Sqrt[a], Rt[Multiply[-1, b, Power[a, -1]], 4]], -1], EllipticF[Asin[Multiply[Rt[Multiply[-1, b, Power[a, -1]], 4], x]], -1]]
```
