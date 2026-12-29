# Chapter01.Section01_02_03_04.ProofsSymbolicExponents: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

11 open tasks, easiest first.
### 1.2.3.4 #24 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, Multiply[n, Power[k, -1]]]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

### 1.2.3.4 #24 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule024XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], EqQ[n2, Multiply[2, n]], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, Multiply[n, Power[k, -1]]]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

### 1.2.3.4 #80 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, -1], FracPart[m]]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[x, Multiply[-1, n]]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[-2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 1.2.3.4 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.87).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, Multiply[n, Power[k, -1]]]]], q], Power[Add[a, Multiply[b, Power[x, Multiply[n, Power[k, -1]]]], Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

### 1.2.3.4 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule023XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.87).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, Multiply[n, Power[k, -1]]]]], q], Power[Add[a, Multiply[b, Power[x, Multiply[n, Power[k, -1]]]], Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

### 1.2.3.4 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], GtQ[f, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.79).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Multiply[e., Power[x_, n_]], q_], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IntegerQ[m], GtQ[f, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, m], Power[Multiply[n, Power[e, Add[Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x], x, Power[x, n]]]
```

### 1.2.3.4 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], GtQ[f, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.78).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Multiply[e., Power[x_, n_]], q_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IntegerQ[m], GtQ[f, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, m], Power[Multiply[n, Power[e, Add[Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, n]]]
```

### 1.2.3.4 #98 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule098LinearPowerTimesPowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[d_, Multiply[e., Power[v_, n_]]], q.], Power[Add[a_, Multiply[b., Power[v_, n_]], Multiply[c., Power[v_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], LinearPairQ[u, v, x], NeQ[v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x, v]]
```

### 1.2.3.4 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], GtQ[f, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Multiply[e., Power[x_, n_]], q_], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IntegerQ[m], GtQ[f, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, m], Power[Multiply[n, Power[e, Add[Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x], x, Power[x, n]]]
```

### 1.2.3.4 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[IntegerQ[m], GtQ[f, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Multiply[e., Power[x_, n_]], q_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IntegerQ[m], GtQ[f, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[f, m], Power[Multiply[n, Power[e, Add[Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, n]]]
```

### 1.2.3.4 #79 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.2 #18, `OSR.Rubi.rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules018To024WithPowersOfXAndQuadraticBinomial` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, -1], FracPart[m]]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[x, Multiply[-1, n]]]], q], Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]], Multiply[c, Power[x, Multiply[-2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
