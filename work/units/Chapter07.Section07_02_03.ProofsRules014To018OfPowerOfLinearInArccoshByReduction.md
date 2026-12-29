# Chapter07.Section07_02_03.ProofsRules014To018OfPowerOfLinearInArccoshByReduction: 7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_03/ProofsRules014To018OfPowerOfLinearInArccoshByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.2.3 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule015TwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule015TwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d1, d2, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d1, d2, Add[p, 1]], -1]], Int[Multiply[Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule015TwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule015TwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d1, d2, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d1, d2, Add[p, 1]], -1]], Int[Multiply[Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.3 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule017QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule017QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #79, `OSR.Rubi.rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[d, Multiply[e, Power[x, 2]]], p]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.2.3 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule017QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule017QuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #79, `OSR.Rubi.rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[d, Multiply[e, Power[x, 2]]], p]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.2.3 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule018TwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule018TwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #93, `OSR.Rubi.rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (similarity 0.75).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], LtQ[n, -1], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]]}
result:     Add[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[x, Power[Add[-1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.2.3 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule018TwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_03Rule018TwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `IntegerQ[Add[p, Power[2, -1]]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #93, `OSR.Rubi.rubi01_02_01_04Version4_16Rule093LinearPowerTimesSqrtLinearOverSqrtQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (similarity 0.75).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], LtQ[n, -1], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]]}
result:     Add[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[x, Power[Add[-1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```
