# Chapter01.Section01_01_03_08.ProofsReciprocalRoots: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.8 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`; `Defined[Expon[Pq, x]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.62).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]], Set[q, Expon[Pq, x]]}, Star[Multiply[-1, g, Power[c, -1]], Subst[Int[Multiply[ExpandToSum[Multiply[Power[x, Multiply[g, q]], ReplaceAll[Pq, Rule[x, Multiply[Power[c, -1], Power[x, Multiply[-1, g]]]]]], x], Power[Add[a, Multiply[b, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, q, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

### 1.1.3.8 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule022XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_complex`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`; `Defined[Expon[Pq, x]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.62).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]], Set[q, Expon[Pq, x]]}, Star[Multiply[-1, g, Power[c, -1]], Subst[Int[Multiply[ExpandToSum[Multiply[Power[x, Multiply[g, q]], ReplaceAll[Pq, Rule[x, Multiply[Power[c, -1], Power[x, Multiply[-1, g]]]]]], x], Power[Add[a, Multiply[b, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, q, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[g, -1]]], -1]]]]]
```
