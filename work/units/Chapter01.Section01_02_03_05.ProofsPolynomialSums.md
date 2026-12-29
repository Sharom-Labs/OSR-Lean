# Chapter01.Section01_02_03_05.ProofsPolynomialSums: 1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_05/ProofsPolynomialSums.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.5 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[n]`; `GtQ[n, 0]`; `LtQ[Expon[Pq, x], Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #43, `OSR.Rubi.rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.7).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1]}
result:     Module[{Set[q, Expon[Pq, x]], i}, Condition[Add[Multiply[-1, x, Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Sum[Add[Multiply[Add[Multiply[Add[Power[b, 2], Multiply[-1, 2, a, c]], Coeff[Pq, x, i]], Multiply[-1, a, b, Coeff[Pq, x, Add[n, i]]]], Power[x, i]], Multiply[c, Add[Multiply[b, Coeff[Pq, x, i]], Multiply[-1, 2, a, Coeff[Pq, x, Add[n, i]]]], Power[x, Add[n, i]]]], {i, 0, Add[n, Multiply[-1, 1]]}]], Star[Multiply[1, Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Sum[Add[Multiply[Add[Multiply[Add[Multiply[Power[b, 2], Add[Multiply[n, Add[p, 1]], i, 1]], Multiply[-1, 2, a, c, Add[Multiply[2, n, Add[p, 1]], i, 1]]], Coeff[Pq, x, i]], Multiply[-1, a, b, Add[i, 1], Coeff[Pq, x, Add[n, i]]]], Power[x, i]], Multiply[c, Add[Multiply[n, Add[Multiply[2, p], 3]], i, 1], Add[Multiply[b, Coeff[Pq, x, i]], Multiply[-1, 2, a, Coeff[Pq, x, Add[n, i]]]], Power[x, Add[n, i]]]], {i, 0, Add[n, Multiply[-1, 1]]}]], x]]], LtQ[q, Multiply[2, n]]]]
```

### 1.2.3.5 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule009PolynomialTimesTrinomialPowerReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[n]`; `GtQ[n, 0]`; `LtQ[Expon[Pq, x], Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #43, `OSR.Rubi.rubi01_01_02_09Rule043LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.7).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], LtQ[p, -1]}
result:     Module[{Set[q, Expon[Pq, x]], i}, Condition[Add[Multiply[-1, x, Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1], Sum[Add[Multiply[Add[Multiply[Add[Power[b, 2], Multiply[-1, 2, a, c]], Coeff[Pq, x, i]], Multiply[-1, a, b, Coeff[Pq, x, Add[n, i]]]], Power[x, i]], Multiply[c, Add[Multiply[b, Coeff[Pq, x, i]], Multiply[-1, 2, a, Coeff[Pq, x, Add[n, i]]]], Power[x, Add[n, i]]]], {i, 0, Add[n, Multiply[-1, 1]]}]], Star[Multiply[1, Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Sum[Add[Multiply[Add[Multiply[Add[Multiply[Power[b, 2], Add[Multiply[n, Add[p, 1]], i, 1]], Multiply[-1, 2, a, c, Add[Multiply[2, n, Add[p, 1]], i, 1]]], Coeff[Pq, x, i]], Multiply[-1, a, b, Add[i, 1], Coeff[Pq, x, Add[n, i]]]], Power[x, i]], Multiply[c, Add[Multiply[n, Add[Multiply[2, p], 3]], i, 1], Add[Multiply[b, Coeff[Pq, x, i]], Multiply[-1, 2, a, Coeff[Pq, x, Add[n, i]]]], Power[x, Add[n, i]]]], {i, 0, Add[n, Multiply[-1, 1]]}]], x]]], LtQ[q, Multiply[2, n]]]]
```
