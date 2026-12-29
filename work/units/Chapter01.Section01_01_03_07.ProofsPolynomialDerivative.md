# Chapter01.Section01_01_03_07.ProofsPolynomialDerivative: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsPolynomialDerivative.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.7 #7 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.49).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, x], IGtQ[n, 0], LtQ[p, -1], LtQ[Expon[Pq, x], Add[n, Multiply[-1, 1]]]}
result:     Add[Multiply[-1, x, Pq, Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, n, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[a, n, Add[p, 1]], -1]], Int[Multiply[ExpandToSum[Add[Multiply[n, Add[p, 1], Pq], D[Multiply[x, Pq], x]], x], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]]], x]]]
```

### 1.1.3.7 #7 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.49).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, x], IGtQ[n, 0], LtQ[p, -1], LtQ[Expon[Pq, x], Add[n, Multiply[-1, 1]]]}
result:     Add[Multiply[-1, x, Pq, Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, n, Add[p, 1]], -1]], Star[Multiply[1, Power[Multiply[a, n, Add[p, 1]], -1]], Int[Multiply[ExpandToSum[Add[Multiply[n, Add[p, 1], Pq], D[Multiply[x, Pq], x]], x], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]]], x]]]
```
