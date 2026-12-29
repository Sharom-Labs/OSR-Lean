# Chapter07.Section07_01_04.ProofsRules030To031OfPowerOfLinearInArcsinhAndXPowerByRewriting: 7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_04/ProofsRules030To031OfPowerOfLinearInArcsinhAndXPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.1.4 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[e, f], Multiply[d, g]], 0]`; `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]`; `IntegerQ[Add[p, Multiply[-1, q]]]`; `GtQ[Power[d, 2], 0]`; `LtQ[Multiply[g, Power[e, -1]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #47, `OSR.Rubi.rubi01_04_03Rule047QuadraticOverProductOfQuadraticBinomialAndSqrtCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[h., x_], m.], Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0], GtQ[d, 0], LtQ[Multiply[g, Power[e, -1]], 0]}
result:     Star[Power[Multiply[-1, Power[d, 2], g, Power[e, -1]], q], Int[Multiply[Power[Multiply[h, x], m], Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]]
```

### 7.1.4 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting`. Current proof: `OSR.Rubi.rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[e, f], Multiply[d, g]], 0]`; `EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0]`; `IntegerQ[Add[p, Multiply[-1, q]]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #65, `OSR.Rubi.rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[h., x_], m.], Power[Add[d_, Multiply[e., x_]], p_], Power[Add[f_, Multiply[g., x_]], q_], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n}, x], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Power[e, 2]], 0], HalfIntegerQ[p, q], GeQ[Add[p, Multiply[-1, q]], 0]}
result:     Star[Multiply[Power[Multiply[-1, Power[d, 2], g, Power[e, -1]], IntPart[q]], Power[Add[d, Multiply[e, x]], FracPart[q]], Power[Add[f, Multiply[g, x]], FracPart[q]], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], FracPart[q]], -1]], Int[Multiply[Power[Multiply[h, x], m], Power[Add[d, Multiply[e, x]], Add[p, Multiply[-1, q]]], Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], q], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], n]], x]]
```
