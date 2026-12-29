# Chapter01.Section01_02_01_06.ProofsLocallyConstantFactor: 1.2.1.6 P(x) (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_06/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.1.6 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_06Rule003PolynomialTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_06Rule003PolynomialTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.7).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, x]], Multiply[2, FracPart[p]]]], -1]], Int[Multiply[Pq, Power[Add[b, Multiply[2, c, x]], Multiply[2, p]]], x]]
```
