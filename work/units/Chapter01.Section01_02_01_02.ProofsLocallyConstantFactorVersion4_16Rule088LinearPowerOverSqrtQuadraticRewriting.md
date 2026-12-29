# Chapter01.Section01_02_01_02.ProofsLocallyConstantFactorVersion4_16Rule088LinearPowerOverSqrtQuadraticRewriting: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsLocallyConstantFactorVersion4_16Rule088LinearPowerOverSqrtQuadraticRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.1.2 #88 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewriting_holds_complex`.
- Review: `EqQ[Power[m, 2], Multiply[1, Power[4, -1]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #33, `OSR.Rubi.rubi01_02_01_02Version4_16Rule033OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.76).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Sqrt[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e}, x], NeQ[Add[Multiply[c, d], Multiply[-1, b, e]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]]}
result:     Multiply[Sqrt[x], Sqrt[Add[b, Multiply[c, x]]], Power[Sqrt[Add[Multiply[b, x], Multiply[c, Power[x, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Multiply[Sqrt[x], Sqrt[Add[b, Multiply[c, x]]]], -1]], x]]
```
