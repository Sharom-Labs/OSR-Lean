# Chapter07.Section07_01_04.ProofsRules015To023OfPowerOfLinearInArcsinhAndXPowerByReduction: 7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_04/ProofsRules015To023OfPowerOfLinearInArcsinhAndXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

10 open tasks, easiest first.
### 7.1.4 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], IGtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[e, Add[m, Multiply[2, p], 1]], -1]], Multiply[-1, Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[Power[c, 2], Add[m, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.1.4 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], IGtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[f, Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[e, Add[m, Multiply[2, p], 1]], -1]], Multiply[-1, Star[Multiply[Power[f, 2], Add[m, Multiply[-1, 1]], Power[Multiply[Power[c, 2], Add[m, Multiply[2, p], 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 2]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]]], Multiply[-1, Star[Multiply[b, f, n, Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.1.4 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `EqQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1], EqQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.4 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `EqQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1], EqQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.4 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1], IGtQ[Multiply[2, p], 0], NeQ[Add[m, Multiply[2, p], 1], 0], IGtQ[m, -3]}
result:     Add[Multiply[Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]], Multiply[-1, Star[Multiply[c, Add[m, Multiply[2, p], 1], Power[Multiply[b, f, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.4 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1], IGtQ[Multiply[2, p], 0], NeQ[Add[m, Multiply[2, p], 1], 0], IGtQ[m, -3]}
result:     Add[Multiply[Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]], Multiply[-1, Star[Multiply[c, Add[m, Multiply[2, p], 1], Power[Multiply[b, f, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.4 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #89, `OSR.Rubi.rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.73).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1]}
result:     Add[Multiply[Power[Multiply[f, x], m], Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.4 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #89, `OSR.Rubi.rubi01_01_02_09Rule089LinearPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.73).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1]}
result:     Add[Multiply[Power[Multiply[f, x], m], Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.4 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], LtQ[p, -1], Not[GtQ[m, 1]], Or[Or[IntegerQ[m], IntegerQ[p]], EqQ[n, 1]]}
result:     Add[Multiply[-1, Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[2, d, f, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[2, f, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.1.4 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], LtQ[p, -1], Not[GtQ[m, 1]], Or[Or[IntegerQ[m], IntegerQ[p]], EqQ[n, 1]]}
result:     Add[Multiply[-1, Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[2, d, f, Add[p, 1]], -1]], Star[Multiply[Add[m, Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[2, f, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```
