# Chapter05.Section05_01_03.ProofsRules011To016OfQuadraticBinomialPowerByReduction: 5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_03/ProofsRules011To016OfQuadraticBinomialPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 5.1.3 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.3 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.3 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 5.1.3 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[-1, x, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Multiply[2, d, Add[p, 1]], -1]], Star[Multiply[Add[Multiply[2, p], 3], Power[Multiply[2, d, Add[p, 1]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[2, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 5.1.3 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.3 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]], Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.3 #11 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 5.1.3 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], GtQ[p, 0]}
result:     Add[Multiply[x, Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Add[Multiply[2, p], 1], -1]], Star[Multiply[2, d, p, Power[Add[Multiply[2, p], 1], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]], Multiply[-1, Star[Multiply[b, c, n, Power[Add[Multiply[2, p], 1], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```
