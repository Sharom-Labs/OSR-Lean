# Chapter07.Section07_01_03.ProofsRule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm: 7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_03/ProofsRule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 7.1.3 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm`. Current proof: `OSR.Rubi.rubi07_01_03Rule002OneOverProductOfSqrtQuadraticBinomialAndLinearInArcsinhClosedForm_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.7 #21, `OSR.Rubi.rubi01_01_02_07Rule021OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Add[a., Multiply[b., Asinh[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]]}
result:     Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Sqrt[Add[1, Multiply[Power[c, 2], Power[x, 2]]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]], Log[Add[a, Multiply[b, Asinh[Multiply[c, x]]]]]]
```
