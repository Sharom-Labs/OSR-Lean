# Chapter01.Section01_02_01_02.ProofsVersion4_16Rules028To048OfLinearPowerAndQuadraticBinomialPowerByRewriting: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsVersion4_16Rules028To048OfLinearPowerAndQuadraticBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.2 #48 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[d, 0]`; `Or[IntegerQ[p], GtQ[a, 0]]`; `Or[IntegerQ[p], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #73, `OSR.Rubi.rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], GtQ[a, 0], GtQ[d, 0], Not[IGtQ[m, 0]]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```

### 1.2.1.2 #48 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Version4_16Rule048LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[d, 0]`; `Or[IntegerQ[p], GtQ[a, 0]]`; `Or[IntegerQ[p], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #73, `OSR.Rubi.rubi01_02_01_02Version4_16Rule073SqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], GtQ[a, 0], GtQ[d, 0], Not[IGtQ[m, 0]]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x]
```
