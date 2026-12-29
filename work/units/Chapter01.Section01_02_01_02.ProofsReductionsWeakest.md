# Chapter01.Section01_02_01_02.ProofsReductionsWeakest: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsReductionsWeakest.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

16 open tasks, easiest first.
### 1.2.1.2 #11 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_real`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.78).

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[Add[Multiply[b, d], Multiply[-1, 2, a, e], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], Multiply[-1, Add[Multiply[2, p], 3], Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], x]]]
```

### 1.2.1.2 #11 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule011LinearTimesQuadraticPowerReduction_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.78).

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], NeQ[p, Multiply[-3, Power[2, -1]]]}
result:     Add[Multiply[Add[Multiply[b, d], Multiply[-1, 2, a, e], Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]]], Multiply[-1, Add[Multiply[2, p], 3], Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Int[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], x]]]
```

### 1.2.1.2 #82 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], LtQ[m, -1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Multiply[Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1]], Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Simp[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #82 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule082LinearPowerOverQuadraticReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], LtQ[m, -1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Multiply[Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]]], -1]], Multiply[1, Power[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Simp[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #77 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[Add[m, -1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.75).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[m, 1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[c, Add[m, Multiply[-1, 1]]], -1]], Multiply[1, Power[c, -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Simp[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]], Multiply[2, c, d, e, x]], x], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #76 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_real`.
- Review: `NeQ[c, 0]`; `NeQ[Add[m, -1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], GtQ[m, 1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[c, Add[m, Multiply[-1, 1]]], -1]], Multiply[1, Power[c, -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Simp[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]], Multiply[e, Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #76 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule076LinearPowerOverQuadraticReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[Add[m, -1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #57, `OSR.Rubi.rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.77).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], GtQ[m, 1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[c, Add[m, Multiply[-1, 1]]], -1]], Multiply[1, Power[c, -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Simp[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]], Multiply[e, Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], x], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #7 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_real`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #72, `OSR.Rubi.rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.74).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[NiceSqrtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]]}
result:     Add[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[2, c], -1], Int[Multiply[1, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]], Multiply[e, Power[Multiply[2, c], -1], Int[Multiply[Add[b, Multiply[2, c, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #7 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule007LinearOverQuadraticExpansion_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #72, `OSR.Rubi.rubi01_02_01_02Version4_16Rule072SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.74).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[NiceSqrtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]]}
result:     Add[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[2, c], -1], Int[Multiply[1, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]], Multiply[e, Power[Multiply[2, c], -1], Int[Multiply[Add[b, Multiply[2, c, x]], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #83 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[m, -1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Multiply[Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Multiply[c, Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[d, Multiply[-1, e, x]], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #83 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule083LinearPowerOverQuadraticBinomialReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #60, `OSR.Rubi.rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], LtQ[m, -1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Multiply[Add[m, 1], Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]]], -1]], Multiply[c, Power[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, 1]], Add[d, Multiply[-1, e, x]], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #77 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule077LinearPowerOverQuadraticBinomialReduction_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[Add[m, -1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #12, `OSR.Rubi.rubi01_02_01_02Rule012LinearPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 0.72).
  Reason: If p (2 c d - b e) ≠ 0, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[m, 1]}
result:     Add[Multiply[e, Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[c, Add[m, Multiply[-1, 1]]], -1]], Multiply[1, Power[c, -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Simp[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]], Multiply[2, c, d, e, x]], x], Power[Add[a, Multiply[c, Power[x, 2]]], -1]], x]]]
```

### 1.2.1.2 #69 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `IntegerQ[m]`; `NeQ[d, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.69).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 1], IGtQ[m, 0], LeQ[m, p]}
result:     Add[Multiply[e, m, Power[d, Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]], Int[Multiply[Add[Power[Add[d, Multiply[e, x]], m], Multiply[-1, e, m, Power[d, Add[m, Multiply[-1, 1]]], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]]
```

### 1.2.1.2 #69 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule069LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `IntegerQ[m]`; `NeQ[d, 0]`; `NeQ[c, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #73, `OSR.Rubi.rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], IGtQ[p, 1], IGtQ[m, 0], LeQ[m, p]}
result:     Add[Multiply[e, m, Power[d, Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[2, c, Add[p, 1]], -1]], Int[Multiply[Add[Power[Add[d, Multiply[e, x]], m], Multiply[-1, e, m, Power[d, Add[m, Multiply[-1, 1]]], x]], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]]
```

### 1.2.1.2 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_real`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.62).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{b, c, e, m}, x], IntegerQ[p]}
result:     Star[Multiply[1, Power[Power[e, p], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, p]], Power[Add[b, Multiply[c, x]], p]], x]]
```

### 1.2.1.2 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Rule023XPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.62).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{b, c, e, m}, x], IntegerQ[p]}
result:     Star[Multiply[1, Power[Power[e, p], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, p]], Power[Add[b, Multiply[c, x]], p]], x]]
```
