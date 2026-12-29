# Chapter01.Section01_02_01_04Version4_16.ProofsClosedForms: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsClosedForms.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.4 #1 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[c, f, Add[m, 2]], Multiply[-1, b, g, Add[m, n, 3]]], 0]`; `NeQ[Add[m, n, 3], 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #23, `OSR.Rubi.rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsSubstitutions` (similarity 0.56).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[f_, Multiply[g., x_]], n.], Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, c, f, g, m, n}, x], EqQ[Add[Multiply[c, f, Add[m, 2]], Multiply[-1, b, g, Add[m, n, 3]]], 0], NeQ[Add[m, n, 3], 0]}
result:     Multiply[c, Power[x, Add[m, 2]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Add[m, n, 3]], -1]]
```

### 1.2.1.4 #1 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[c, f, Add[m, 2]], Multiply[-1, b, g, Add[m, n, 3]]], 0]`; `NeQ[Add[m, n, 3], 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #23, `OSR.Rubi.rubi01_02_01_04Rule023OneOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsSubstitutions` (similarity 0.56).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[f_, Multiply[g., x_]], n.], Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]]], x_symbol]
Rubi tests: {FreeQ[{b, c, f, g, m, n}, x], EqQ[Add[Multiply[c, f, Add[m, 2]], Multiply[-1, b, g, Add[m, n, 3]]], 0], NeQ[Add[m, n, 3], 0]}
result:     Multiply[c, Power[x, Add[m, 2]], Power[Add[f, Multiply[g, x]], Add[n, 1]], Power[Multiply[g, Add[m, n, 3]], -1]]
```
