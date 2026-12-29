# Chapter01.Section01_02_01_03Version4_16.ProofsReductions: 1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_03Version4_16/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 1.2.1.3 #52 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #56, `OSR.Rubi.rubi01_02_01_03Version4_16Rule056LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[c, e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, g, Add[Multiply[c, d], Multiply[2, c, d, p], Multiply[-1, b, e, p]]], Multiply[g, c, e, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[-1, p, Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[c, e, f, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Add[m, Multiply[2, p], 2]], Multiply[g, Add[Multiply[a, e, Add[Multiply[b, e], Multiply[-1, 2, c, d, m], Multiply[b, e, m]]], Multiply[b, d, Add[Multiply[b, e, p], Multiply[-1, c, d], Multiply[-1, 2, c, d, p]]]]], Multiply[Add[Multiply[c, e, f, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, Multiply[2, p], 2]], Multiply[g, Add[Multiply[Power[b, 2], Power[e, 2], Add[p, m, 1]], Multiply[-1, 2, Power[c, 2], Power[d, 2], Add[1, Multiply[2, p]]], Multiply[-1, c, e, Add[Multiply[b, d, Add[m, Multiply[-1, 2, p]]], Multiply[2, a, e, Add[m, Multiply[2, p], 1]]]]]]], x]], x]], x]]]
```

### 1.2.1.3 #52 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule052LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #56, `OSR.Rubi.rubi01_02_01_03Version4_16Rule056LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules048To056OfLinearPowerAndLinear` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[c, e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, g, Add[Multiply[c, d], Multiply[2, c, d, p], Multiply[-1, b, e, p]]], Multiply[g, c, e, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[-1, p, Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[c, e, f, Add[Multiply[b, d], Multiply[-1, 2, a, e]], Add[m, Multiply[2, p], 2]], Multiply[g, Add[Multiply[a, e, Add[Multiply[b, e], Multiply[-1, 2, c, d, m], Multiply[b, e, m]]], Multiply[b, d, Add[Multiply[b, e, p], Multiply[-1, c, d], Multiply[-1, 2, c, d, p]]]]], Multiply[Add[Multiply[c, e, f, Add[Multiply[2, c, d], Multiply[-1, b, e]], Add[m, Multiply[2, p], 2]], Multiply[g, Add[Multiply[Power[b, 2], Power[e, 2], Add[p, m, 1]], Multiply[-1, 2, Power[c, 2], Power[d, 2], Add[1, Multiply[2, p]]], Multiply[-1, c, e, Add[Multiply[b, d, Add[m, Multiply[-1, 2, p]]], Multiply[2, a, e, Add[m, Multiply[2, p], 1]]]]]]], x]], x]], x]]]
```

### 1.2.1.3 #51 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[m, -1]`; `NeQ[e, 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], RationalQ[p], Greater[p, 0], Or[Or[LtQ[m, -1], EqQ[p, 1]], And[IntegerQ[p], Not[RationalQ[m]]]], NeQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, d, g, Add[Multiply[2, p], 1]], Multiply[e, g, Add[m, 1], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[p, Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[g, Add[Multiply[2, a, e], Multiply[2, a, e, m]]], Multiply[Add[Multiply[g, Add[Multiply[2, c, d], Multiply[4, c, d, p]]], Multiply[-1, 2, c, e, f, Add[m, Multiply[2, p], 2]]], x]], x]], x]]]
```

### 1.2.1.3 #51 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule051LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[m, -1]`; `NeQ[e, 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], RationalQ[p], Greater[p, 0], Or[Or[LtQ[m, -1], EqQ[p, 1]], And[IntegerQ[p], Not[RationalQ[m]]]], NeQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, d, g, Add[Multiply[2, p], 1]], Multiply[e, g, Add[m, 1], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[p, Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[g, Add[Multiply[2, a, e], Multiply[2, a, e, m]]], Multiply[Add[Multiply[g, Add[Multiply[2, c, d], Multiply[4, c, d, p]]], Multiply[-1, 2, c, e, f, Add[m, Multiply[2, p], 2]]], x]], x]], x]]]
```

### 1.2.1.3 #50 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[m, -1]`; `NeQ[e, 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #70, `OSR.Rubi.rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules070To072OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], RationalQ[p], Greater[p, 0], Or[Or[LtQ[m, -1], EqQ[p, 1]], And[IntegerQ[p], Not[RationalQ[m]]]], NeQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, d, g, Add[Multiply[2, p], 1]], Multiply[e, g, Add[m, 1], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[p, Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[g, Add[Multiply[b, d], Multiply[2, a, e], Multiply[2, a, e, m], Multiply[2, b, d, p]]], Multiply[-1, f, b, e, Add[m, Multiply[2, p], 2]], Multiply[Add[Multiply[g, Add[Multiply[2, c, d], Multiply[b, e], Multiply[b, e, m], Multiply[4, c, d, p]]], Multiply[-1, 2, c, e, f, Add[m, Multiply[2, p], 2]]], x]], x]], x]]]
```

### 1.2.1.3 #50 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule050LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[m, -1]`; `NeQ[e, 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #70, `OSR.Rubi.rubi01_02_01_03Version4_16Rule070LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules070To072OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], RationalQ[p], Greater[p, 0], Or[Or[LtQ[m, -1], EqQ[p, 1]], And[IntegerQ[p], Not[RationalQ[m]]]], NeQ[m, -1], Not[ILtQ[Add[m, Multiply[2, p], 1], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, d, g, Add[Multiply[2, p], 1]], Multiply[e, g, Add[m, 1], x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[p, Power[Multiply[Power[e, 2], Add[m, 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[g, Add[Multiply[b, d], Multiply[2, a, e], Multiply[2, a, e, m], Multiply[2, b, d, p]]], Multiply[-1, f, b, e, Add[m, Multiply[2, p], 2]], Multiply[Add[Multiply[g, Add[Multiply[2, c, d], Multiply[b, e], Multiply[b, e, m], Multiply[4, c, d, p]]], Multiply[-1, 2, c, e, f, Add[m, Multiply[2, p], 2]]], x]], x]], x]]]
```

### 1.2.1.3 #53 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[c, e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, g, c, d, Add[Multiply[2, p], 1]], Multiply[g, c, e, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[2, p, Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[f, a, c, Power[e, 2], Add[m, Multiply[2, p], 2]], Multiply[a, c, d, e, g, m], Multiply[-1, Add[Multiply[Power[c, 2], f, d, e, Add[m, Multiply[2, p], 2]], Multiply[-1, g, Add[Multiply[Power[c, 2], Power[d, 2], Add[Multiply[2, p], 1]], Multiply[a, c, Power[e, 2], Add[m, Multiply[2, p], 1]]]]], x]], x]], x]]]
```

### 1.2.1.3 #53 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_03Version4_16Rule053LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[m, Multiply[2, p], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #57, `OSR.Rubi.rubi01_02_01_03Version4_16Rule057LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules057To058OfLinearPowerAndLinearByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Add[f., Multiply[g., x_]], Power[Add[a_, Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[p, 0], Or[Or[IntegerQ[p], Not[RationalQ[m]]], And[GeQ[m, -1], LtQ[m, 0]]], Not[ILtQ[Add[m, Multiply[2, p]], 0]], Or[Or[IntegerQ[m], IntegerQ[p]], IntegersQ[Multiply[2, m], Multiply[2, p]]]}
result:     Add[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[Multiply[c, e, f, Add[m, Multiply[2, p], 2]], Multiply[-1, g, c, d, Add[Multiply[2, p], 1]], Multiply[g, c, e, Add[m, Multiply[2, p], 1], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1]], Multiply[2, p, Power[Multiply[c, Power[e, 2], Add[m, Multiply[2, p], 1], Add[m, Multiply[2, p], 2]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Simp[Add[Multiply[f, a, c, Power[e, 2], Add[m, Multiply[2, p], 2]], Multiply[a, c, d, e, g, m], Multiply[-1, Add[Multiply[Power[c, 2], f, d, e, Add[m, Multiply[2, p], 2]], Multiply[-1, g, Add[Multiply[Power[c, 2], Power[d, 2], Add[Multiply[2, p], 1]], Multiply[a, c, Power[e, 2], Add[m, Multiply[2, p], 1]]]]], x]], x]], x]]]
```
