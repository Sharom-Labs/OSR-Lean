# Chapter01.Section01_01_03_08.ProofsPolynomialCoefficients: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsPolynomialCoefficients.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.8 #19 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule019XPowerTimesPolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule019XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.53).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], IGtQ[n, 0], LtQ[m, -1], LeQ[Add[n, Multiply[-1, 1]], Expon[Pq, x]]}
result:     With[{Set[Pq0, Coeff[Pq, x, 0]]}, Condition[Add[Multiply[Pq0, Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, c, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, c, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, 1]], ExpandToSum[Add[Multiply[2, a, Add[m, 1], Add[Pq, Multiply[-1, Pq0]], Power[x, -1]], Multiply[-1, 2, b, Pq0, Add[m, Multiply[n, Add[p, 1]], 1], Power[x, Add[n, Multiply[-1, 1]]]]], x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]], NeQ[Pq0, 0]]]
```

### 1.1.3.8 #19 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule019XPowerTimesPolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule019XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.53).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], IGtQ[n, 0], LtQ[m, -1], LeQ[Add[n, Multiply[-1, 1]], Expon[Pq, x]]}
result:     With[{Set[Pq0, Coeff[Pq, x, 0]]}, Condition[Add[Multiply[Pq0, Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, c, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, c, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[c, x], Add[m, 1]], ExpandToSum[Add[Multiply[2, a, Add[m, 1], Add[Pq, Multiply[-1, Pq0]], Power[x, -1]], Multiply[-1, 2, b, Pq0, Add[m, Multiply[n, Add[p, 1]], 1], Power[x, Add[n, Multiply[-1, 1]]]]], x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]], NeQ[Pq0, 0]]]
```
