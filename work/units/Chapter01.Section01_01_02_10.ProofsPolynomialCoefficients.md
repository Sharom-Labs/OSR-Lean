# Chapter01.Section01_01_02_10.ProofsPolynomialCoefficients: 1.1.2.10 P(x) (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_10/ProofsPolynomialCoefficients.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.2.10 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #26, `OSR.Rubi.rubi01_01_03_02Rule026XPowerOverFractionalPowerOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.66).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, Power[x, 2]], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], LtQ[Add[Expon[Pq, x], Multiply[2, p], 1], 0]}
result:     With[{Set[A, Coeff[Pq, x, 0]], Set[Q, PolynomialQuotient[Add[Pq, Multiply[-1, Coeff[Pq, x, 0]]], Power[x, 2], x]]}, Add[Multiply[A, x, Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[a, -1]], Star[Multiply[1, Power[a, -1]], Int[Multiply[Power[x, 2], Power[Add[a, Multiply[b, Power[x, 2]]], p], Add[Multiply[a, Q], Multiply[-1, A, b, Add[Multiply[2, p], 3]]]], x]]]]
```

### 1.1.2.10 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.1 #32, `OSR.Rubi.rubi01_02_02_01Rule032OneOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsWithPrincipalValues` (similarity 0.68).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, Power[x, 2]], ILtQ[Add[p, Multiply[1, Power[2, -1]]], 0], LtQ[Add[Expon[Pq, x], Multiply[2, p], 1], 0]}
result:     With[{Set[A, Coeff[Pq, x, 0]], Set[Q, PolynomialQuotient[Add[Pq, Multiply[-1, Coeff[Pq, x, 0]]], Power[x, 2], x]]}, Add[Multiply[A, x, Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[a, -1]], Star[Multiply[1, Power[a, -1]], Int[Multiply[Power[x, 2], Power[Add[a, Multiply[b, Power[x, 2]]], p], Add[Multiply[a, Q], Multiply[-1, A, b, Add[Multiply[2, p], 3]]]], x]]]]
```
