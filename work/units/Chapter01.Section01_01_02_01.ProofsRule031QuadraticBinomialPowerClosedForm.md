# Chapter01.Section01_01_02_01.ProofsRule031QuadraticBinomialPowerClosedForm: 1.1.2.1 (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_01/ProofsRule031QuadraticBinomialPowerClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.2.1 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm`. Current proof: `OSR.Rubi.rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.nint (.app2 .mul (.int 2) (.var "p")), .gt (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "p") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition a > 0 can't be wider: for every other a ≠ 0, (a w)^p = a^p w^p with w = 1 + b x^2/a is false in an open set of x, where the arguments of a and w add up to a number outside (-π, π].
- Closest exact range: 1.1.2.1 #18, `OSR.Rubi.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsSubstitutions` (similarity 0.63).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, p}, x], Not[IntegerQ[Multiply[2, p]]], GtQ[a, 0]}
result:     Multiply[Power[a, p], x, Hypergeometric2F1[Multiply[-1, p], Multiply[1, Power[2, -1]], Add[Multiply[1, Power[2, -1]], 1], Multiply[-1, b, Power[x, 2], Power[a, -1]]]]
```
