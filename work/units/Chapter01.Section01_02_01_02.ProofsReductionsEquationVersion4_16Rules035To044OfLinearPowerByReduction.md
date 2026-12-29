# Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules035To044OfLinearPowerByReduction: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsReductionsEquationVersion4_16Rules035To044OfLinearPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 1.2.1.2 #41 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], GtQ[m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]], Multiply[-1, Power[e, 2], Add[m, p], Power[Multiply[c, Add[p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

### 1.2.1.2 #41 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule041LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], GtQ[m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[p, 1]], -1]], Multiply[-1, Power[e, 2], Add[m, p], Power[Multiply[c, Add[p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

### 1.2.1.2 #35 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, p, 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[LtQ[m, -2], EqQ[Add[m, Multiply[2, p], 1], 0]], NeQ[Add[m, p, 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Add[m, p, 1]], -1]], Multiply[-1, c, p, Power[Multiply[Power[e, 2], Add[m, p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #35 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule035LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, p, 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[LtQ[m, -2], EqQ[Add[m, Multiply[2, p], 1], 0]], NeQ[Add[m, p, 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Add[m, p, 1]], -1]], Multiply[-1, c, p, Power[Multiply[Power[e, 2], Add[m, p, 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 2]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #43 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1]], Multiply[Add[m, p], Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #43 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule043LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1]], Multiply[Add[m, p], Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #39 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], LtQ[0, m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, Multiply[2, p], 2], Power[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

### 1.2.1.2 #39 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule039LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[p, -1], LtQ[0, m, 1], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, Multiply[2, p], 2], Power[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], x]]]
```

### 1.2.1.2 #37 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[LeQ[-2, m, 0], EqQ[Add[m, p, 1], 0]], NeQ[Add[m, Multiply[2, p], 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Add[m, Multiply[2, p], 1]], -1]], Multiply[-1, p, Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[Power[e, 2], Add[m, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #37 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule037LinearPowerTimesQuadraticPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[LeQ[-2, m, 0], EqQ[Add[m, p, 1], 0]], NeQ[Add[m, Multiply[2, p], 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Add[m, Multiply[2, p], 1]], -1]], Multiply[-1, p, Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[Power[e, 2], Add[m, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]]], x]]]
```

### 1.2.1.2 #44 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #12, `OSR.Rubi.rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.82).
  Reason: If p (2 c d - b e) ≠ 0, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1]], Multiply[2, c, d, Add[m, p], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.2 #44 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #12, `OSR.Rubi.rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.82).
  Reason: If p (2 c d - b e) ≠ 0, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[m, 1], NeQ[Add[m, Multiply[2, p], 1], 0], IntegerQ[Multiply[2, p]]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1]], Multiply[2, c, d, Add[m, p], Power[Multiply[c, Add[m, Multiply[2, p], 1]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]]]
```
