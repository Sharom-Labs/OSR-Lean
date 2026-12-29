# Chapter01.Section01_04_01.ProofsSymbolicExponents: 1.4.1 Algebraic function simplification

File: `OSR/Rubi/Chapter01/Section01_04_01/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

14 open tasks, easiest first.
### 1.4.1 #69 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Power[Multiply[c., Power[x_, -1]], n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[c, Power[x, -1]]]]
```

### 1.4.1 #69 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule069XPowerTimesBinomialPowerSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Power[Multiply[c., Power[x_, -1]], n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[c, Power[x, -1]]]]
```

### 1.4.1 #70 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule070XPowerTimesBinomialPowerSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[a., Multiply[b., Power[Multiply[c., Power[x_, -1]], n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, c, Power[Multiply[d, x], m], Power[Multiply[c, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[c, Power[x, -1]]]]
```

### 1.4.1 #75 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[-2, n]]`; `Or[IntegerQ[m], GtQ[d, 0]]`; `Or[IntegerQ[Multiply[2, n]], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.82).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[-2, n]], IntegerQ[Multiply[2, n]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[d, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[Power[d, Multiply[2, n]], -1], Power[x, Multiply[2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #73 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule073XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #28, `OSR.Rubi.rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsQuotientBySquareRoot` (similarity 0.8).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[Multiply[d., Power[x_, -1]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, d, Power[Multiply[e, x], m], Power[Multiply[d, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #68 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule068BinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.77).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[a., Multiply[b., Power[Multiply[c., Power[x_, -1]], n_]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x]}
result:     Star[Multiply[-1, c], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Power[x, 2], -1]], x], x, Multiply[c, Power[x, -1]]]]
```

### 1.4.1 #74 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule074TrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule074TrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[-2, n]]`; `Or[IntegerQ[Multiply[2, n]], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.79).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Power[Add[a., Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[x_, n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[-2, n]], IntegerQ[Multiply[2, n]]}
result:     Star[Multiply[-1, d], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[Power[d, Multiply[2, n]], -1], Power[x, Multiply[2, n]]]], p], Power[Power[x, 2], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #72 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #28, `OSR.Rubi.rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsQuotientBySquareRoot` (similarity 0.77).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[Multiply[d., Power[x_, -1]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[2, n]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[d, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #76 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule076XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[-2, n]]`; `Or[IntegerQ[Multiply[2, n]], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p}, x], EqQ[n2, Multiply[-2, n]], Not[IntegerQ[m]], IntegerQ[Multiply[2, n]]}
result:     Star[Multiply[-1, d, Power[Multiply[e, x], m], Power[Multiply[d, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[Power[d, Multiply[2, n]], -1], Power[x, Multiply[2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #71 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule071TrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule071TrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.73).

```
pattern:    Int[Power[Add[a., Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[Multiply[d., Power[x_, -1]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[2, n]]}
result:     Star[Multiply[-1, d], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[x, 2], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #71 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule071TrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule071TrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.72).

```
pattern:    Int[Power[Add[a., Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[Multiply[d., Power[x_, -1]], n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[2, n]]}
result:     Star[Multiply[-1, d], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[x, 2], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #74 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule074TrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule074TrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[-2, n]]`; `Or[IntegerQ[Multiply[2, n]], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.66).

```
pattern:    Int[Power[Add[a., Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[x_, n2.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[-2, n]], IntegerQ[Multiply[2, n]]}
result:     Star[Multiply[-1, d], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[Power[d, Multiply[2, n]], -1], Power[x, Multiply[2, n]]]], p], Power[Power[x, 2], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #72 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule072XPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[Multiply[d., Power[x_, -1]], n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[2, n]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[d, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[d, Power[x, -1]]]]
```

### 1.4.1 #75 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_04_01Rule075XPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[-2, n]]`; `Or[IntegerQ[m], GtQ[d, 0]]`; `Or[IntegerQ[Multiply[2, n]], GtQ[d, 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.1 #68, `OSR.Rubi.rubi01_04_01Rule068BinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_01.ProofsSymbolicExponents` (similarity 0.56).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[Multiply[d., Power[x_, -1]], n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], EqQ[n2, Multiply[-2, n]], IntegerQ[Multiply[2, n]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[d, Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[Power[d, Multiply[2, n]], -1], Power[x, Multiply[2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[d, Power[x, -1]]]]
```
