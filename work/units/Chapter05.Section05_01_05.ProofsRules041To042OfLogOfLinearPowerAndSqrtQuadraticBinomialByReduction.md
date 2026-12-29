# Chapter05.Section05_01_05.ProofsRules041To042OfLogOfLinearPowerAndSqrtQuadraticBinomialByReduction: 5.1.5 u (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_05/ProofsRules041To042OfLogOfLinearPowerAndSqrtQuadraticBinomialByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.1.5 #42 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_01_05Rule042LogOfLinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .gt (.var "d") (.int 0), .int (.var "n"), .gt (.var "n") (.int 0), .ne (.var "h") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 - c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 5.1.5 #30, `OSR.Rubi.rubi05_01_05Rule030HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.68).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Add[Multiply[-1, Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Add[f, Multiply[g, x]], -1]], x]]]
```

### 5.1.5 #41 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_01_05Rule041LogOfLinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .gt (.var "d") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .ne (.var "h") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 - c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 5.1.5 #29, `OSR.Rubi.rubi05_01_05Rule029HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.67).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], GtQ[d, 0], IGtQ[n, 0]}
result:     Add[Multiply[Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Add[f, Multiply[g, x]], -1]], x]]]]
```
