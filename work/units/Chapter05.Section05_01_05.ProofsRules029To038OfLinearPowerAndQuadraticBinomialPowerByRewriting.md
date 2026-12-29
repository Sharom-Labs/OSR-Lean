# Chapter05.Section05_01_05.ProofsRules029To038OfLinearPowerAndQuadraticBinomialPowerByRewriting: 5.1.5 u (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_05/ProofsRules029To038OfLinearPowerAndQuadraticBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 5.1.5 #29 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #37, `OSR.Rubi.rubi05_01_05Rule037HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #37, `OSR.Rubi.rubi05_01_05Rule037HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #38, `OSR.Rubi.rubi05_01_05Rule038HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #38, `OSR.Rubi.rubi05_01_05Rule038HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #37 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #37 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #38 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #30, `OSR.Rubi.rubi05_01_05Rule030HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #38 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #30, `OSR.Rubi.rubi05_01_05Rule030HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.94).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.5 #35 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.72).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], GtQ[d, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Sin[x]]], m]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.5 #35 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.72).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], GtQ[d, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Sin[x]]], m]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.5 #36 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #30, `OSR.Rubi.rubi05_01_05Rule030HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.72).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], GtQ[d, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[-1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Cos[x]]], m]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.5 #36 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `GtQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #30, `OSR.Rubi.rubi05_01_05Rule030HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.72).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IntegerQ[m], GtQ[d, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[-1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Cos[x]]], m]], x], x, Acos[Multiply[c, x]]]]
```
