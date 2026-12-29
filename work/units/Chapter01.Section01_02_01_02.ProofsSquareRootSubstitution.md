# Chapter01.Section01_02_01_02.ProofsSquareRootSubstitution: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsSquareRootSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.2 #89 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_real`.
- Review: `Not[IntegerQ[m]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.2.1.2 #73, `OSR.Rubi.rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.78).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]]}
result:     Multiply[2, Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x], x, Sqrt[x]]]
```

### 1.2.1.2 #89 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_complex`.
- Review: `Not[IntegerQ[m]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula can also hold for some other parameters, where the powers have a value for another reason.
- Closest exact range: 1.2.1.2 #73, `OSR.Rubi.rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.78).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Power[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]]}
result:     Multiply[2, Subst[Int[Multiply[Power[x, Add[Multiply[2, m], 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x], x, Sqrt[x]]]
```
