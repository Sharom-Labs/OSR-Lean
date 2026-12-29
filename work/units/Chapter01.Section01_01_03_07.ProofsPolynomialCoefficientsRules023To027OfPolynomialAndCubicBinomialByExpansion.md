# Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules023To027OfPolynomialAndCubicBinomialByExpansion: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsPolynomialCoefficientsRules023To027OfPolynomialAndCubicBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.7 #23 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #32, `OSR.Rubi.rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.49).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[Add[Int[Multiply[Add[A, Multiply[B, x]], Power[Add[a, Multiply[b, Power[x, 3]]], -1]], x], Star[C, Int[Multiply[Power[x, 2], Power[Add[a, Multiply[b, Power[x, 3]]], -1]], x]]], Or[EqQ[Add[Multiply[a, Power[B, 3]], Multiply[-1, b, Power[A, 3]]], 0], Not[RationalQ[Multiply[a, Power[b, -1]]]]]]]
```

### 1.1.3.7 #23 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule023PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #32, `OSR.Rubi.rubi01_01_03_07Rule032LinearOverSqrtCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.49).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[Add[Int[Multiply[Add[A, Multiply[B, x]], Power[Add[a, Multiply[b, Power[x, 3]]], -1]], x], Star[C, Int[Multiply[Power[x, 2], Power[Add[a, Multiply[b, Power[x, 3]]], -1]], x]]], Or[EqQ[Add[Multiply[a, Power[B, 3]], Multiply[-1, b, Power[A, 3]]], 0], Not[RationalQ[Multiply[a, Power[b, -1]]]]]]]
```
