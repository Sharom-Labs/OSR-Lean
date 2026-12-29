# Chapter05.Section05_01_04.ProofsRules001To048BySubstitution: 5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_04/ProofsRules001To048BySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

14 open tasks, easiest first.
### 5.1.4 #41 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.65).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Sin[x], m]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.4 #41 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.65).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Sin[x], m]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.4 #42 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.65).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Cos[x], m]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.4 #42 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.65).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0], IntegerQ[m]}
result:     Star[Multiply[-1, Power[Power[c, Add[m, 1]], -1], Simp[Multiply[Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Cos[x], m]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.4 #47 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.58).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asin[Multiply[c, x]]]]]]
```

### 5.1.4 #47 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.58).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asin[Multiply[c, x]]]]]]
```

### 5.1.4 #48 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.58).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[-1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acos[Multiply[c, x]]]]]]
```

### 5.1.4 #48 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.58).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[Multiply[2, p], 2], 0], IGtQ[m, 0]}
result:     Star[Multiply[-1, Power[Multiply[b, Power[c, Add[m, 1]]], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], m], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acos[Multiply[c, x]]]]]]
```

### 5.1.4 #6 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.53).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cos[x], Sin[x]], -1]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.4 #6 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.53).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cos[x], Sin[x]], -1]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.4 #1 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Tan[x]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.4 #1 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Tan[x]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.4 #2 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Cot[x]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.4 #2 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.48).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[x_, Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Cot[x]], x], x, Acos[Multiply[c, x]]]]
```
