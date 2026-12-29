# Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules045To094WithPowersOfLinear: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsReductionsEquationVersion4_16Rules045To094WithPowersOfLinear.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 1.2.1.2 #59 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule059LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule059LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[m, Multiply[2, p], 3], 0], LtQ[p, -1], GtQ[m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[d, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]], Multiply[-1, d, e, Add[m, Multiply[-1, 1]], Power[Multiply[b, Add[p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

### 1.2.1.2 #59 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule059LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule059LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[m, Multiply[2, p], 3], 0], LtQ[p, -1], GtQ[m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[d, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]], Multiply[-1, d, e, Add[m, Multiply[-1, 1]], Power[Multiply[b, Add[p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

### 1.2.1.2 #45 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule045LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule045LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, p, 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[m, 0], NeQ[Add[m, p, 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[-1, e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1]], Multiply[c, Add[m, Multiply[2, p], 2], Power[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #45 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule045LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule045LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, p, 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[m, 0], NeQ[Add[m, p, 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[-1, e, Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1]], Multiply[c, Add[m, Multiply[2, p], 2], Power[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #66 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule066LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule066LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[e, 0]`; `NeQ[b, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[m, Multiply[2, p], 3], 0], LtQ[m, -1], Or[Or[IntegerQ[Multiply[2, p]], And[IntegerQ[m], RationalQ[p]]], IntegerQ[Multiply[Add[m, Multiply[2, p], 3], Power[2, -1]]]]}
result:     Add[Multiply[-2, b, d, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Power[d, 2], Add[m, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[Power[b, 2], Add[m, Multiply[2, p], 3], Power[Multiply[Power[d, 2], Add[m, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #66 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule066LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule066LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[e, 0]`; `NeQ[b, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[m, Multiply[2, p], 3], 0], LtQ[m, -1], Or[Or[IntegerQ[Multiply[2, p]], And[IntegerQ[m], RationalQ[p]]], IntegerQ[Multiply[Add[m, Multiply[2, p], 3], Power[2, -1]]]]}
result:     Add[Multiply[-2, b, d, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[Power[d, 2], Add[m, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[Power[b, 2], Add[m, Multiply[2, p], 3], Power[Multiply[Power[d, 2], Add[m, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #93 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule093LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule093LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Add[m, Multiply[2, p], 2], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[d, b], Multiply[-1, 2, a, e], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1]], Multiply[p, Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #93 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule093LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule093LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Add[m, Multiply[2, p], 2], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[d, b], Multiply[-1, 2, a, e], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1]], Multiply[p, Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #94 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule094LinearPowerTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule094LinearPowerTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #15, `OSR.Rubi.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.83).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[m, Multiply[2, p], 2], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[-2, a, e], Multiply[2, c, d, x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Multiply[-1, 4, a, c, p, Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #94 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule094LinearPowerTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule094LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `EqQ[Add[m, Multiply[2, p], 2], 0]`; `NeQ[Add[Multiply[2, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #15, `OSR.Rubi.rubi01_02_01_02Rule015LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.83).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[m, Multiply[2, p], 2], 0], GtQ[p, 0]}
result:     Add[Multiply[-1, Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[-2, a, e], Multiply[2, c, d, x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Multiply[-1, 4, a, c, p, Power[Multiply[2, Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #54 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule054OneOverProductOfLinearAndQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule054OneOverProductOfLinearAndQuadraticExpansion_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.72).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., x_]], Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Add[Multiply[-4, b, c, Power[Multiply[d, Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[1, Power[Add[b, Multiply[2, c, x]], -1]], x]], Multiply[Power[b, 2], Power[Multiply[Power[d, 2], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Add[d, Multiply[e, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #54 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule054OneOverProductOfLinearAndQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule054OneOverProductOfLinearAndQuadraticExpansion_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #12, `OSR.Rubi.rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.69).
  Reason: If p (2 c d - b e) ≠ 0, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., x_]], Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Add[Multiply[-4, b, c, Power[Multiply[d, Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[1, Power[Add[b, Multiply[2, c, x]], -1]], x]], Multiply[Power[b, 2], Power[Multiply[Power[d, 2], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Add[d, Multiply[e, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```
