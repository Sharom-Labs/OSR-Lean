# Chapter05.Section05_01_04.ProofsRule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution: 5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_04/ProofsRule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.1.4 #5 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_real` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.53).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cos[x], Sin[x]], -1]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.4 #5 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.4 #49, `OSR.Rubi.rubi05_01_04Rule049HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_04.ProofsQuadraticHalfShiftsWithMagnitude` (similarity 0.53).
  Reason: At x = a = f = p = 1, d = −4 and all remaining parameters zero, the integrand is −4. The old test rejects the integer exponent, and simply dropping that test would ask for a square root of −4, outside OSR’s root domain. Shift the exponent on |d + e x²| and keep the original sign or phase raised to p; no extra parameter condition is needed.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Multiply[x_, Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Cos[x], Sin[x]], -1]], x], x, Asin[Multiply[c, x]]]]
```
