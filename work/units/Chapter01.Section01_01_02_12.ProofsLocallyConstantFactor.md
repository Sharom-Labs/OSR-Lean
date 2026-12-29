# Chapter01.Section01_01_02_12.ProofsLocallyConstantFactor: 1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_12/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.2.12 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_12Rule009LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #26, `OSR.Rubi.rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, m, p}, x], PolyQ[Pq, x], EqQ[Add[Multiply[b, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Not[IGtQ[m, 0]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, x]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[b, x, Power[e, -1]]], FracPart[p]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[b, Power[e, -1], x]], p], Pq], x]]
```
