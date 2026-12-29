# Chapter07.Section07_02_04.ProofsRules021To024OfPowerOfLinearInArccoshAndXPowerByReduction: 7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_04/ProofsRules021To024OfPowerOfLinearInArccoshAndXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.2.4 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule022XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule022XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, m}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], GtQ[p, 0], Not[LtQ[m, -1]]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[2, d1, d2, p, Power[Add[m, Multiply[2, p], 1], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule022XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule022XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.81).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, m}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], GtQ[p, 0], Not[LtQ[m, -1]]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[2, d1, d2, p, Power[Add[m, Multiply[2, p], 1], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d1, Multiply[e1, x]], Add[p, Multiply[-1, 1]]], Power[Add[d2, Multiply[e2, x]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0], Not[LtQ[m, -1]]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[2, d, p, Power[Add[m, Multiply[2, p], 1], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule021XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0], Not[LtQ[m, -1]]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1]], Star[Multiply[2, d, p, Power[Add[m, Multiply[2, p], 1], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.2.4 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], ILtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Star[Multiply[Power[c, 2], Add[m, Multiply[2, p], 3], Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.2.4 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], ILtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Star[Multiply[Power[c, 2], Add[m, Multiply[2, p], 3], Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.2.4 #24 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], ILtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d1, d2, f, Add[m, 1]], -1]], Star[Multiply[Power[c, 2], Add[m, Multiply[2, p], 3], Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.2.4 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d1_, Multiply[e1., x_]], p_], Power[Add[d2_, Multiply[e2., x_]], p_], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, p}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], GtQ[n, 0], ILtQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d1, Multiply[e1, x]], Add[p, 1]], Power[Add[d2, Multiply[e2, x]], Add[p, 1]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n], Power[Multiply[d1, d2, f, Add[m, 1]], -1]], Star[Multiply[Power[c, 2], Add[m, Multiply[2, p], 3], Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d1, Multiply[e1, x]], p], Power[Add[d2, Multiply[e2, x]], p], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```
