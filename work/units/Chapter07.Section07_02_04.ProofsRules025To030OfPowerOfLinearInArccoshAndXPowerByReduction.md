# Chapter07.Section07_02_04.ProofsRules025To030OfPowerOfLinearInArccoshAndXPowerByReduction: 7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_04/ProofsRules025To030OfPowerOfLinearInArccoshAndXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 7.2.4 #25 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], IGtQ[m, 1]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[2, e, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], IGtQ[m, 1]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[2, e, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], IGtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[e, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[Power[c, 2], Add[m, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], IGtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[e, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[Power[c, 2], Add[m, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #26 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule026XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule026XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #43, `OSR.Rubi.rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], LtQ[p, -1], IGtQ[m, 1]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e1, e2, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[2, e1, e2, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule026XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule026XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #43, `OSR.Rubi.rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], LtQ[p, -1], IGtQ[m, 1]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, e1, e2, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[2, e1, e2, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], IGtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[e1, e2, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[Power[c, 2], Add[m, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], IGtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[e1, e2, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[Power[c, 2], Add[m, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #28 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule028XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule028XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, m}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], LtQ[p, -1], Not[GtQ[m, 1]], Or[IntegerQ[m], EqQ[n, 1]]}
result:     Add[Multiply[-1, Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d1, d2, f, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, p], 3], Power[Multiply[2, d1, d2, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, f, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule028XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule028XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, m}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], LtQ[p, -1], Not[GtQ[m, 1]], Or[IntegerQ[m], EqQ[n, 1]]}
result:     Add[Multiply[-1, Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d1, d2, f, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, p], 3], Power[Multiply[2, d1, d2, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, f, Add[p, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], Not[GtQ[m, 1]], Or[Or[IntegerQ[m], IntegerQ[p]], EqQ[n, 1]]}
result:     Add[Multiply[-1, Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d, f, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, f, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], Not[GtQ[m, 1]], Or[Or[IntegerQ[m], IntegerQ[p]], EqQ[n, 1]]}
result:     Add[Multiply[-1, Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[2, d, f, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, f, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```
