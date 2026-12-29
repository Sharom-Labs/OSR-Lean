# Chapter01.Section01_01_03_01.ProofsWithPrincipalValuesOfQuarterPowers: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsWithPrincipalValuesOfQuarterPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.1 #14 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule014OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule014OneOverBinomialExpansion_holds_real`.
- Review: `NeQ[Rt[Multiply[a, Power[b, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The samples found no failure inside the conditions.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[n, Power[4, -1]], 1], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], 4]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], 4]]]}, Add[Star[Multiply[r, Power[Multiply[2, Sqrt[2], a], -1]], Int[Multiply[Add[Multiply[Sqrt[2], r], Multiply[-1, s, Power[x, Multiply[n, Power[4, -1]]]]], Power[Add[Power[r, 2], Multiply[-1, Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]], Star[Multiply[r, Power[Multiply[2, Sqrt[2], a], -1]], Int[Multiply[Add[Multiply[Sqrt[2], r], Multiply[s, Power[x, Multiply[n, Power[4, -1]]]]], Power[Add[Power[r, 2], Multiply[Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]]]]
```

### 1.1.3.1 #14 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_01Rule014OneOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_01Rule014OneOverBinomialExpansion_holds_complex`.
- Review: `NeQ[Rt[Multiply[a, Power[b, -1]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The samples found no failure inside the conditions.
- Closest exact range: 1.1.3.1 #15, `OSR.Rubi.rubi01_01_03_01Rule015OneOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules012To015OfQuarticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], IGtQ[Multiply[n, Power[4, -1]], 1], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[r, Numerator[Rt[Multiply[a, Power[b, -1]], 4]]], Set[s, Denominator[Rt[Multiply[a, Power[b, -1]], 4]]]}, Add[Star[Multiply[r, Power[Multiply[2, Sqrt[2], a], -1]], Int[Multiply[Add[Multiply[Sqrt[2], r], Multiply[-1, s, Power[x, Multiply[n, Power[4, -1]]]]], Power[Add[Power[r, 2], Multiply[-1, Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]], Star[Multiply[r, Power[Multiply[2, Sqrt[2], a], -1]], Int[Multiply[Add[Multiply[Sqrt[2], r], Multiply[s, Power[x, Multiply[n, Power[4, -1]]]]], Power[Add[Power[r, 2], Multiply[Sqrt[2], r, s, Power[x, Multiply[n, Power[4, -1]]]], Multiply[Power[s, 2], Power[x, Multiply[n, Power[2, -1]]]]], -1]], x]]]]
```
