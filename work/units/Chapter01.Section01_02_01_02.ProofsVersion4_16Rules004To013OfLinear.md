# Chapter01.Section01_02_01_02.ProofsVersion4_16Rules004To013OfLinear: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsVersion4_16Rules004To013OfLinear.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.2 #4 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[p, -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[p, -1]}
result:     Multiply[d, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]]
```

### 1.2.1.2 #4 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule004LinearTimesQuadraticPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[p, -1]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #16, `OSR.Rubi.rubi01_02_01_02Rule016OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], NeQ[p, -1]}
result:     Multiply[d, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, Add[p, 1]], -1]]
```
