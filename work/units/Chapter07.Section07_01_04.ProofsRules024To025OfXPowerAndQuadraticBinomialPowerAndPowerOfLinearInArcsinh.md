# Chapter07.Section07_01_04.ProofsRules024To025OfXPowerAndQuadraticBinomialPowerAndPowerOfLinearInArcsinh: 7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_04/ProofsRules024To025OfXPowerAndQuadraticBinomialPowerAndPowerOfLinearInArcsinh.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.1.4 #25 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.91).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], Not[IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]], Or[EqQ[m, -1], EqQ[m, -2]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```

### 7.1.4 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex`.
- Review: `Not[IntegerQ[p]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.91).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[Add[p, Multiply[1, Power[2, -1]]], 0], Not[IGtQ[Multiply[Add[m, 1], Power[2, -1]], 0]], Or[EqQ[m, -1], EqQ[m, -2]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]], Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[1, Power[2, -1]]]]], x], x]
```
