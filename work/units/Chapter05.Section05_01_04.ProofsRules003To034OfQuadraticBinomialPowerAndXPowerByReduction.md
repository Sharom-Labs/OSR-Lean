# Chapter05.Section05_01_04.ProofsRules003To034OfQuadraticBinomialPowerAndXPowerByReduction: 5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_04/ProofsRules003To034OfQuadraticBinomialPowerAndXPowerByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 5.1.4 #34 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1], EqQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[-1, Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]]], x]]]
```

### 5.1.4 #34 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1], EqQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[-1, Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]]], x]]]
```

### 5.1.4 #8 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.4 #8 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.4 #33 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1], EqQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 5.1.4 #33 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 1], 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], LtQ[n, -1], EqQ[Add[m, Multiply[2, p], 1], 0]}
result:     Add[Multiply[Power[Multiply[f, x], m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[f, m, Power[Multiply[b, c, Add[n, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 5.1.4 #7 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 5.1.4 #7 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `EqQ[Add[m, Multiply[2, p], 3], 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], EqQ[Add[m, Multiply[2, p], 3], 0], NeQ[m, -1]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Multiply[d, f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, c, n, Power[Multiply[f, Add[m, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 5.1.4 #3 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.46).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.4 #3 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.46).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]
```

### 5.1.4 #4 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.45).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```

### 5.1.4 #4 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction`. Current proof: `OSR.Rubi.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.45).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[n, 0], NeQ[p, -1]}
result:     Add[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, 1]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Multiply[2, e, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[b, n, Power[Multiply[2, c, Add[p, 1]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Int[Multiply[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, Multiply[-1, 1]]]], x]]]]
```
