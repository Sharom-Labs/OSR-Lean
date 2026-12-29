# Chapter01.Section01_02_02_04.ProofsSymbolicExponents: 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_04/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.2.4 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.4 #86, `OSR.Rubi.rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules084To089WithPowersOfXAndQuadraticBinomialByExpansion` (similarity 0.67).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Multiply[e., Power[x_, 2]], q_], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, p, q}, x], Not[IntegerQ[q]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[Multiply[2, Power[e, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.4 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_complex`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.4 #86, `OSR.Rubi.rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules084To089WithPowersOfXAndQuadraticBinomialByExpansion` (similarity 0.67).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Multiply[e., Power[x_, 2]], q_], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, p, q}, x], Not[IntegerQ[q]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[Multiply[2, Power[e, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.4 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.4 #86, `OSR.Rubi.rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules084To089WithPowersOfXAndQuadraticBinomialByExpansion` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Multiply[e., Power[x_, 2]], q_], Power[Add[a_, Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, e, p, q}, x], Not[IntegerQ[q]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[Multiply[2, Power[e, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.4 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_complex`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.4 #86, `OSR.Rubi.rubi01_02_02_04Rule086XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules084To089WithPowersOfXAndQuadraticBinomialByExpansion` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Multiply[e., Power[x_, 2]], q_], Power[Add[a_, Multiply[c., Power[x_, 4]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, e, p, q}, x], Not[IntegerQ[q]], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[Multiply[2, Power[e, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Multiply[e, x], Add[q, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.4 #7 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.4 #66, `OSR.Rubi.rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]}
result:     Multiply[1, Power[2, -1], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[d, Multiply[e, x]], q], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```

### 1.2.2.4 #7 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.2.2.4 #66, `OSR.Rubi.rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]}
result:     Multiply[1, Power[2, -1], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[d, Multiply[e, x]], q], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], x, Power[x, 2]]]
```
