# Chapter07.Section07_02_04.ProofsRules003To018OfPowerOfLinearInArccoshAndXPowerByReduction: 7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_04/ProofsRules003To018OfPowerOfLinearInArccoshAndXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 7.2.4 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.85).

```
pattern:    Int[Multiply[x_, Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.85).

```
pattern:    Int[Multiply[x_, Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.2.4 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.2.4 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], GtQ[p, 0], LtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[2, e1, e2, p, Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule018XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], GtQ[p, 0], LtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[2, e1, e2, p, Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #79, `OSR.Rubi.rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction` (similarity 0.78).

```
pattern:    Int[Multiply[x_, Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e1, e2, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #79, `OSR.Rubi.rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules079To084OfXAndLinearPowerByReduction` (similarity 0.78).

```
pattern:    Int[Multiply[x_, Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e1, e2, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0], LtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[2, e, p, Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0], LtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[2, e, p, Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #12, `OSR.Rubi.rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, m, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d1, d2, f, Add[m, 1]], -1]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.2.4 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule007XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #12, `OSR.Rubi.rubi01_02_01_07Version4_16Rule012QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, m, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d1, d2, f, Add[m, 1]], -1]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```
