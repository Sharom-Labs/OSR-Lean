# Chapter01.Section01_02_02_03.ProofsLocallyConstantFactorRules107To109OfSqrtQuadraticBinomialByRewriting: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsLocallyConstantFactorRules107To109OfSqrtQuadraticBinomialByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.2.3 #109 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_03Rule109SqrtQuarticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #51, `OSR.Rubi.rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.69).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[x, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Sqrt[Add[c, Multiply[a, Power[Power[x, 4], -1]]]]], -1]], Int[Multiply[x, Sqrt[Add[c, Multiply[a, Power[Power[x, 4], -1]]]], Power[Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]], -1]], x]]
```

### 1.2.2.3 #108 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_03Rule108SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #84, `OSR.Rubi.rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.67).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[x, Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Sqrt[Add[c, Multiply[b, Power[Power[x, 2], -1]], Multiply[a, Power[Power[x, 4], -1]]]]], -1]], Int[Multiply[x, Sqrt[Add[c, Multiply[b, Power[Power[x, 2], -1]], Multiply[a, Power[Power[x, 4], -1]]]], Power[Sqrt[Add[e, Multiply[d, Power[Power[x, 2], -1]]]], -1]], x]]
```

### 1.2.2.3 #107 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_03Rule107SqrtQuarticTrinomialOverSqrtQuadraticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, d], Multiply[-1, b, e]], 0]`; `NeQ[a, 0]`; `NeQ[d, 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #49, `OSR.Rubi.rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.64).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[c, d], Multiply[-1, b, e]], 0], Not[And[GtQ[a, 0], GtQ[d, 0]]]}
result:     Star[Multiply[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Sqrt[Multiply[Add[d, Multiply[e, Power[x, 2]]], Power[d, -1]]], Power[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Sqrt[Multiply[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Power[a, -1]]]], -1]], Int[Multiply[Sqrt[Add[1, Multiply[b, Power[a, -1], Power[x, 2]], Multiply[c, Power[a, -1], Power[x, 4]]]], Power[Sqrt[Add[1, Multiply[e, Power[d, -1], Power[x, 2]]]], -1]], x]]
```
