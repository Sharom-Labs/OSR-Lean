# Chapter01.Section01_01_04_02.ProofsReductions: 1.1.4.2 (c x)^m (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_02/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.4.2 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_real`.
- Review: `NeQ[n, j]`; `EqQ[Add[m, Multiply[n, p], n, Multiply[-1, j], 1], 0]`; `Or[IntegerQ[j], GtQ[c, 0]]`; `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, m, n, p}, x], Not[IntegerQ[p]], NeQ[n, j], EqQ[Add[m, Multiply[n, p], n, Multiply[-1, j], 1], 0], Or[IntegerQ[j], GtQ[c, 0]]}
result:     Multiply[-1, Power[c, Add[j, Multiply[-1, 1]]], Power[Multiply[c, x], Add[m, Multiply[-1, j], 1]], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, j]], Add[p, 1]], -1]]
```

### 1.1.4.2 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_01_04_02Rule002XPowerTimesPowerOfXPowerSumClosedForm_holds_complex`.
- Review: `NeQ[n, j]`; `EqQ[Add[m, Multiply[n, p], n, Multiply[-1, j], 1], 0]`; `Or[IntegerQ[j], GtQ[c, 0]]`; `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, m, n, p}, x], Not[IntegerQ[p]], NeQ[n, j], EqQ[Add[m, Multiply[n, p], n, Multiply[-1, j], 1], 0], Or[IntegerQ[j], GtQ[c, 0]]}
result:     Multiply[-1, Power[c, Add[j, Multiply[-1, 1]]], Power[Multiply[c, x], Add[m, Multiply[-1, j], 1]], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, Add[n, Multiply[-1, j]], Add[p, 1]], -1]]
```
