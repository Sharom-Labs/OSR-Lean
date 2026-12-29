# Chapter01.Section01_02_04_02.ProofsQuotientBySquareRoot: 1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_02/ProofsQuotientBySquareRoot.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.4.2 #3 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_04_02Rule003XPowerOverSqrtOfXPowerSumSubstitution`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule003XPowerOverSqrtOfXPowerSumSubstitution_holds_real`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[m, Add[Multiply[q, Power[2, -1]], Multiply[-1, 1]]]`; `NeQ[n, q]`; `NeQ[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For c = 0 the formula holds for every r.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (same family).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, q, r}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[m, Add[Multiply[q, Power[2, -1]], Multiply[-1, 1]]]}
result:     Star[Multiply[-2, Power[Add[n, Multiply[-1, q]], -1]], Subst[Int[Multiply[1, Power[Add[Multiply[4, a], Multiply[-1, Power[x, 2]]], -1]], x], x, Multiply[Power[x, Add[m, 1]], Add[Multiply[2, a], Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, r]]]], -1]]]]
```

### 1.2.4.2 #3 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_04_02Rule003XPowerOverSqrtOfXPowerSumSubstitution`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule003XPowerOverSqrtOfXPowerSumSubstitution_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `EqQ[m, Add[Multiply[q, Power[2, -1]], Multiply[-1, 1]]]`; `NeQ[n, q]`; `NeQ[Add[Power[b, 2], Multiply[Multiply[Multiply[-1, 4], a], c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For c = 0 the formula holds for every r.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (same family).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, q, r}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[m, Add[Multiply[q, Power[2, -1]], Multiply[-1, 1]]]}
result:     Star[Multiply[-2, Power[Add[n, Multiply[-1, q]], -1]], Subst[Int[Multiply[1, Power[Add[Multiply[4, a], Multiply[-1, Power[x, 2]]], -1]], x], x, Multiply[Power[x, Add[m, 1]], Add[Multiply[2, a], Multiply[b, Power[x, Add[n, Multiply[-1, q]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, r]]]], -1]]]]
```
