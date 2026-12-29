# Chapter07.Section07_02_03.ProofsRules003To004InClosedForm: 7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_03/ProofsRules003To004InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.2.3 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm`. Current proof: `OSR.Rubi.rubi07_02_03Rule003OneOverProductOfSqrtQuadraticBinomialAndLinearInArccoshClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #23, `OSR.Rubi.rubi01_01_02_09Rule023HalfShiftWithMagnitude_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsHalfShiftWithMagnitude` (similarity 0.71).
  Reason: At x = 0, d = −1, f = a = m = 1 and the remaining coefficients zero, the integrand has value −1 over both fields. The old exponent test excludes this point, and its residual square root of the powered affine base has no value. Shift the half power on the positive magnitude and keep the sign or phase power instead. There is no additional parameter condition.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0]}
result:     Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], -1]]], Log[Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.3 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm`. Current proof: `OSR.Rubi.rubi07_02_03Rule004OneOverProductOfTwoSqrtsOfLinearAndLinearInArccoshClosedForm_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.3 #20, `OSR.Rubi.rubi01_01_01_03Version4_16Rule020OneOverProductOfTwoSqrtsOfLinearAndLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]]}
result:     Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Sqrt[Add[1, Multiply[c, x]]], Power[Sqrt[Add[d1, Multiply[e1, x]]], -1]]], Simp[Multiply[Sqrt[Add[-1, Multiply[c, x]]], Power[Sqrt[Add[d2, Multiply[e2, x]]], -1]]], Log[Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```
