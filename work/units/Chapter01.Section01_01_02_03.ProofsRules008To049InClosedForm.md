# Chapter01.Section01_01_02_03.ProofsRules008To049InClosedForm: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRules008To049InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.2.3 #49 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real`.
- Review: `Lean statement's conditions: [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .gt (.int 0) (.var "a"), .gt (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions are kept: b = -a d/c, so a + b x^2 = (-a/c) (d x^2 - c), and the sine of the first argument of EllipticE is √(2 c)/√(c + d x^2). For general other a, c, or d over ℂ, the root of the product and the product of the roots have opposite signs on an open set of x.
- Closest exact range: 1.1.2.3 #51, `OSR.Rubi.rubi01_01_02_03Rule051SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsWithPrincipalValuesByRotation` (same family).
  Reason: Over ℂ the formula also holds for some parameters that are left out.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Power[Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], PosQ[Multiply[d, Power[c, -1]]], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], LtQ[a, 0], GtQ[c, 0]}
result:     Add[Multiply[x, Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], -1]], Multiply[Sqrt[Multiply[-2, a]], x, Power[Sqrt[Multiply[d, Power[x, 2]]], -1], EllipticE[Asin[Multiply[Sqrt[Multiply[2, c]], Power[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], -1]]], Multiply[1, Power[2, -1]]]]]
```

### 1.1.2.3 #49 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .gt (.int 0) (.var "a"), .gt (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The conditions are kept: b = -a d/c, so a + b x^2 = (-a/c) (d x^2 - c), and the sine of the first argument of EllipticE is √(2 c)/√(c + d x^2). For general other a, c, or d over ℂ, the root of the product and the product of the roots have opposite signs on an open set of x.
- Closest exact range: 1.1.2.3 #12, `OSR.Rubi.rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsQuotientBySquareRoot` (similarity 0.53).
  Reason: For a = 0 the result has no value.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Power[Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], PosQ[Multiply[d, Power[c, -1]]], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], LtQ[a, 0], GtQ[c, 0]}
result:     Add[Multiply[x, Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], -1]], Multiply[Sqrt[Multiply[-2, a]], x, Power[Sqrt[Multiply[d, Power[x, 2]]], -1], EllipticE[Asin[Multiply[Sqrt[Multiply[2, c]], Power[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], -1]]], Multiply[1, Power[2, -1]]]]]
```
