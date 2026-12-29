# Chapter01.Section01_01_02_08.ProofsReductions: 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_08/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.1.2.8 #32 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #31, `OSR.Rubi.rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], GtQ[p, 0], LtQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]]}
result:     Add[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, 1], x]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Star[Multiply[2, p, Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[a, d, Add[m, 1]], Multiply[-1, b, c, Add[m, Multiply[2, p], 2], x]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.1.2.8 #32 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule032XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #31, `OSR.Rubi.rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], GtQ[p, 0], LtQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]]}
result:     Add[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, 1], x]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Star[Multiply[2, p, Power[Multiply[e, Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[a, d, Add[m, 1]], Multiply[-1, b, c, Add[m, Multiply[2, p], 2], x]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.1.2.8 #33 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #31, `OSR.Rubi.rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[e, Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Star[Multiply[2, a, p, Power[Multiply[Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Int[Multiply[Power[Multiply[e, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, Multiply[2, p], 1], x]]], x]]]
```

### 1.1.2.8 #33 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule033XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #31, `OSR.Rubi.rubi01_01_02_08Rule031XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction` (same family).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Multiply[e, x], Add[m, 1]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[Multiply[e, Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Star[Multiply[2, a, p, Power[Multiply[Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Int[Multiply[Power[Multiply[e, x], m], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Add[Multiply[c, Add[m, Multiply[2, p], 2]], Multiply[d, Add[m, Multiply[2, p], 1], x]]], x]]]
```

### 1.1.2.8 #117 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_08Rule117XPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule117XPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[Multiply[2, m], 5], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #88, `OSR.Rubi.rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Sqrt[Add[c_, Multiply[d., x_]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], Not[LtQ[m, -1]], IntegerQ[Multiply[2, m]]}
result:     Add[Multiply[2, Power[Multiply[e, x], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Multiply[e, Add[Multiply[2, m], 5]], -1]], Star[Multiply[1, Power[Add[Multiply[2, m], 5], -1]], Int[Multiply[Power[Multiply[e, x], m], Add[Multiply[3, a, c], Multiply[2, a, d, x], Multiply[b, c, Power[x, 2]]], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]], -1]], x]]]
```

### 1.1.2.8 #117 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_08Rule117XPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_01_02_08Rule117XPowerTimesSqrtLinearTimesSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[Multiply[2, m], 5], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #88, `OSR.Rubi.rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Sqrt[Add[c_, Multiply[d., x_]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], Not[LtQ[m, -1]], IntegerQ[Multiply[2, m]]}
result:     Add[Multiply[2, Power[Multiply[e, x], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Multiply[e, Add[Multiply[2, m], 5]], -1]], Star[Multiply[1, Power[Add[Multiply[2, m], 5], -1]], Int[Multiply[Power[Multiply[e, x], m], Add[Multiply[3, a, c], Multiply[2, a, d, x], Multiply[b, c, Power[x, 2]]], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]], -1]], x]]]
```
