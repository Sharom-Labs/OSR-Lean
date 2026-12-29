# Chapter05.Section05_01_04.ProofsRules055To060OfXPowerAndQuadraticBinomialPowerByRewriting: 5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_04/ProofsRules055To060OfXPowerAndQuadraticBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.1.4 #59 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting`. Current proof: `OSR.Rubi.rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_complex`.
- Review: `GtQ[Power[d, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions on d and g/e can't be weaker over ℂ. The formula compares √(d + e x) √(f + g x) with √(-d^2 g/e) √(1 - c^2 x^2). Both sides change their sign where the argument of a root crosses the negative real axis. If g/e is not negative or d is not real, the sign of one side changes at some x where the other one stays, so the formula fails on an open set of x.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.71).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[h., x_], m.], Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0], GtQ[d, 0], LtQ[Multiply[g, Power[e, -1]], 0]}
result:     Star[Power[Multiply[-1, Power[d, 2], g, Power[e, -1]], q], Int[Multiply[Power[Multiply[h, x], m], Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], n]], x]]
```

### 5.1.4 #60 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting`. Current proof: `OSR.Rubi.rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_complex`.
- Review: `GtQ[Power[d, 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions on d and g/e can't be weaker over ℂ. The formula compares √(d + e x) √(f + g x) with √(-d^2 g/e) √(1 - c^2 x^2). Both sides change their sign where the argument of a root crosses the negative real axis. If g/e is not negative or d is not real, the sign of one side changes at some x where the other one stays, so the formula fails on an open set of x.
- Closest exact range: 5.1.4 #50, `OSR.Rubi.rubi05_01_04Rule050HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.71).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Multiply[h., x_], m.], Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, Power[e, 2]]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0], GtQ[d, 0], LtQ[Multiply[g, Power[e, -1]], 0]}
result:     Star[Power[Multiply[-1, Power[d, 2], g, Power[e, -1]], q], Int[Multiply[Power[Multiply[h, x], m], Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], n]], x]]
```
