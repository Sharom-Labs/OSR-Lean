# Chapter05.Section05_01_03.ProofsRules021To022OfQuadraticBinomialPowerByReduction: 5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_03/ProofsRules021To022OfQuadraticBinomialPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.1.3 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1]}
result:     Add[Multiply[-1, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 5.1.3 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1]}
result:     Add[Multiply[-1, Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 5.1.3 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1]}
result:     Add[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]]], x]]]
```

### 5.1.3 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #14, `OSR.Rubi.rubi01_02_01_04Rule014QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRule014QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1]}
result:     Add[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[c, Add[Multiply[2, p], 1], Power[Multiply[b, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[x, Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]]], x]]]
```
