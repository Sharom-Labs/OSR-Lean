# Chapter01.Section01_01_03_08.ProofsRemainderSums: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsRemainderSums.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.8 #13 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule013XPowerTimesPolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule013XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`; `IntegerQ[n]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.33).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, x], IGtQ[n, 0], LtQ[p, -1], ILtQ[m, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Module[{Set[Q, PolynomialQuotient[Multiply[a, Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]], Power[x, m], Pq], Add[a, Multiply[b, Power[x, n]]], x]], Set[R, PolynomialRemainder[Multiply[a, Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]], Power[x, m], Pq], Add[a, Multiply[b, Power[x, n]]], x]], i}, Add[Multiply[-1, x, R, Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[Power[a, 2], n, Add[p, 1], Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]]], -1]], Star[Multiply[1, Power[Multiply[a, n, Add[p, 1], Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], ExpandToSum[Add[Multiply[n, Add[p, 1], Power[x, Multiply[-1, m]], Q], Sum[Multiply[Add[Multiply[n, Add[p, 1]], i, 1], Power[a, -1], Coeff[R, x, i], Power[x, Add[i, Multiply[-1, m]]]], {i, 0, Add[n, Multiply[-1, 1]]}]], x]], x]]]]]
```

### 1.1.3.8 #13 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule013XPowerTimesPolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule013XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[Add[p, 1], 0]`; `IntegerQ[n]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.33).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, x], IGtQ[n, 0], LtQ[p, -1], ILtQ[m, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Module[{Set[Q, PolynomialQuotient[Multiply[a, Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]], Power[x, m], Pq], Add[a, Multiply[b, Power[x, n]]], x]], Set[R, PolynomialRemainder[Multiply[a, Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]], Power[x, m], Pq], Add[a, Multiply[b, Power[x, n]]], x]], i}, Add[Multiply[-1, x, R, Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[Power[a, 2], n, Add[p, 1], Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]]], -1]], Star[Multiply[1, Power[Multiply[a, n, Add[p, 1], Power[b, Add[Floor[Multiply[Add[q, Multiply[-1, 1]], Power[n, -1]]], 1]]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], ExpandToSum[Add[Multiply[n, Add[p, 1], Power[x, Multiply[-1, m]], Q], Sum[Multiply[Add[Multiply[n, Add[p, 1]], i, 1], Power[a, -1], Coeff[R, x, i], Power[x, Add[i, Multiply[-1, m]]]], {i, 0, Add[n, Multiply[-1, 1]]}]], x]], x]]]]]
```
