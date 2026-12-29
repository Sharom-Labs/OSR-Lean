# Chapter01.Section01_01_04_03.ProofsLocallyConstantFactor: 1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_04_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.4.3 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_complex`.
- Review: `EqQ[jn, Add[j, n]]`; `NeQ[n, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, jn.]]], p_], Power[Add[c_, Multiply[d., Power[x_, n.]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, j, m, n, p, q}, x], EqQ[jn, Add[j, n]], Not[IntegerQ[p]], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], Not[And[EqQ[n, 1], EqQ[j, 1]]]}
result:     Star[Multiply[Power[e, IntPart[m]], Power[Multiply[e, x], FracPart[m]], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, Add[j, n]]]], FracPart[p]], Power[Multiply[Power[x, Add[FracPart[m], Multiply[j, FracPart[p]]]], Power[Add[a, Multiply[b, Power[x, n]]], FracPart[p]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[j, p]]], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[c, Multiply[d, Power[x, n]]], q]], x]]
```
