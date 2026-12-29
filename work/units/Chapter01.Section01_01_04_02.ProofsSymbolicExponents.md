# Chapter01.Section01_01_04_02.ProofsSymbolicExponents: 1.1.4.2 (c x)^m (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_02/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.4.2 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_02Rule024LinearPowerTimesPowerOfPowerSumInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_01_04_02Rule024LinearPowerTimesPowerOfPowerSumInLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.64).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[Multiply[a., Power[v_, j.]], Multiply[b., Power[v_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, j, m, n, p}, x], LinearPairQ[u, v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], p]], x], x, v]]
```
