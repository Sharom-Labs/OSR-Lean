# Chapter01.Section01_02_01_02.ProofsLinearShift: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsLinearShift.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.1.2 #81 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[Add[Multiply[4, a], Multiply[Multiply[-1, Power[b, 2]], Power[c, -1]]], 0]]`; `NeQ[c, 0]`; `NeQ[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.
- Closest exact range: 1.2.1.2 #40, `OSR.Rubi.rubi01_02_01_02Rule040OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], GtQ[Add[Multiply[4, a], Multiply[-1, Power[b, 2], Power[c, -1]]], 0], IntegerQ[Multiply[4, p]]}
result:     Star[Multiply[1, Power[Power[Multiply[-4, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], p], -1]], Subst[Int[Multiply[Power[Simp[Add[1, Multiply[-1, Power[x, 2], Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]], x], p], Power[Simp[Add[Multiply[2, c, d], Multiply[-1, b, e], Multiply[e, x]], x], -1]], x], x, Add[b, Multiply[2, c, x]]]]
```
