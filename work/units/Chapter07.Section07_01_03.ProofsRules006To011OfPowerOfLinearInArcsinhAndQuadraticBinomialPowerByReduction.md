# Chapter07.Section07_01_03.ProofsRules006To011OfPowerOfLinearInArcsinhAndQuadraticBinomialPowerByReduction: 7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_03/ProofsRules006To011OfPowerOfLinearInArcsinhAndQuadraticBinomialPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.1.3 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.2 #4, `OSR.Rubi.rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_02.ProofsRule004XPowerTimesPowerOfLinearInArcsinhSubstitution` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1]}
result:     Add[Multiply[Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.3 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.1.3 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 7.1.3 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[e, Multiply[Power[c, 2], d]], LtQ[n, -1]}
result:     Add[Multiply[Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.1.3 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.1.3 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 7.1.3 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #23, `OSR.Rubi.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_real` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[-1, Star[Multiply[b, c, n, Power[d, -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```

### 7.1.3 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction`. Current proof: `OSR.Rubi.rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.5.1 #23, `OSR.Rubi.rubi05_05_01Rule023XTimesQuadraticBinomialPowerTimesLinearInArcsecReduction_holds_complex` in `OSR.Rubi.Chapter05.Section05_05_01.ProofsRules023To024OfXAndQuadraticBinomialPowerByReduction` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Power[Add[d_, Multiply[e., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[n, 0]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Multiply[d, Sqrt[Add[d, Multiply[e, Power[x, 2]]]]], -1]], Multiply[-1, Star[Multiply[b, c, n, Power[d, -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Int[Multiply[x, Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], -1]], x]]]]
```
