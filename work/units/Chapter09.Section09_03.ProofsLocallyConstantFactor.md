# Chapter09.Section09_03.ProofsLocallyConstantFactor: 9.3 Miscellaneous integration rules

File: `OSR/Rubi/Chapter09/Section09_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 9.3 #49 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi09_03Rule049FunctionTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi09_03Rule049FunctionTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.77).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[u_, Power[Add[a., Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], Not[AlgebraicFunctionQ[u, x]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], Power[Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, p]], -1]], Int[Multiply[u, Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, p]]], x]]
```

### 9.3 #43 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi09_03Rule043FunctionTimesBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi09_03Rule043FunctionTimesBinomialPowerRewriting_holds_complex`.
- Review: `NeQ[Multiply[-1, n], 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.67).

```
pattern:    Int[Multiply[u., Power[Add[a., Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, p}, x], Not[IntegerQ[p]], ILtQ[n, 0], Not[RationalFunctionQ[u, x]], IntegerQ[Add[p, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[Power[b, IntPart[p]], Power[Add[a, Multiply[b, Power[x, n]]], FracPart[p]], Power[Multiply[Power[x, Multiply[n, FracPart[p]]], Power[Add[1, Multiply[a, Power[x, Multiply[-1, n]], Power[b, -1]]], FracPart[p]]], -1]], Int[Multiply[u, Power[x, Multiply[n, p]], Power[Add[1, Multiply[a, Power[x, Multiply[-1, n]], Power[b, -1]]], p]], x]]
```
