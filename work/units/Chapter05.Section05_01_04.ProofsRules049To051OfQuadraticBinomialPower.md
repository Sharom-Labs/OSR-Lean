# Chapter05.Section05_01_04.ProofsRules049To051OfQuadraticBinomialPower: 5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_04/ProofsRules049To051OfQuadraticBinomialPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.1.4 #49 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.93).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], Not[IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]], Or[EqQ[m, -1], EqQ[m, -2]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.4 #49 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.93).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], Not[IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]], Or[EqQ[m, -1], EqQ[m, -2]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.4 #50 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.93).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], Not[IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]], Or[EqQ[m, -1], EqQ[m, -2]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 5.1.4 #50 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.93).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], Not[IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]], Or[EqQ[m, -1], EqQ[m, -2]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```
