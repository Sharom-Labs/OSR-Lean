# Chapter01.Section01_01_03_08.ProofsPolynomialReductions: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.8 #20 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[n, p], 1], 0]`; `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.41).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[With[{Set[Pqq, Coeff[Pq, x, q]]}, Add[Multiply[Pqq, Power[Multiply[c, x], Add[m, q, Multiply[-1, n], 1]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, Power[c, Add[q, Multiply[-1, n], 1]], Add[m, q, Multiply[n, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Add[m, q, Multiply[n, p], 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], ExpandToSum[Add[Multiply[b, Add[m, q, Multiply[n, p], 1], Add[Pq, Multiply[-1, Pqq, Power[x, q]]]], Multiply[-1, a, Pqq, Add[m, q, Multiply[-1, n], 1], Power[x, Add[q, Multiply[-1, n]]]]], x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]]], And[And[NeQ[Add[m, q, Multiply[n, p], 1], 0], GreaterEqual[Add[q, Multiply[-1, n]], 0]], Or[IntegerQ[Multiply[2, p]], IntegerQ[Add[p, Multiply[Add[q, 1], Power[Multiply[2, n], -1]]]]]]]]
```

### 1.1.3.8 #20 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[Add[m, Expon[Pq, x], Multiply[n, p], 1], 0]`; `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.41).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], PolyQ[Pq, x], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[With[{Set[Pqq, Coeff[Pq, x, q]]}, Add[Multiply[Pqq, Power[Multiply[c, x], Add[m, q, Multiply[-1, n], 1]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, Power[c, Add[q, Multiply[-1, n], 1]], Add[m, q, Multiply[n, p], 1]], -1]], Star[Multiply[1, Power[Multiply[b, Add[m, q, Multiply[n, p], 1]], -1]], Int[Multiply[Power[Multiply[c, x], m], ExpandToSum[Add[Multiply[b, Add[m, q, Multiply[n, p], 1], Add[Pq, Multiply[-1, Pqq, Power[x, q]]]], Multiply[-1, a, Pqq, Add[m, q, Multiply[-1, n], 1], Power[x, Add[q, Multiply[-1, n]]]]], x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]]], And[And[NeQ[Add[m, q, Multiply[n, p], 1], 0], GreaterEqual[Add[q, Multiply[-1, n]], 0]], Or[IntegerQ[Multiply[2, p]], IntegerQ[Add[p, Multiply[Add[q, 1], Power[Multiply[2, n], -1]]]]]]]]
```
