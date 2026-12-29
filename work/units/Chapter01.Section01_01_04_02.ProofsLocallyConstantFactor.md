# Chapter01.Section01_01_04_02.ProofsLocallyConstantFactor: 1.1.4.2 (c x)^m (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_02/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.4.2 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_02Rule023XPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_01_04_02Rule023XPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `NeQ[Add[n, Multiply[-1, j]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.56).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, j, m, n, p}, x], Not[IntegerQ[p]], NeQ[n, j], PosQ[Add[n, Multiply[-1, j]]]}
result:     Star[Multiply[Power[c, IntPart[m]], Power[Multiply[c, x], FracPart[m]], Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, n]]], FracPart[p]], Power[Multiply[Power[x, Add[FracPart[m], Multiply[j, FracPart[p]]]], Power[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, j]]]]], FracPart[p]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[j, p]]], Power[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, j]]]]], p]], x]]
```
