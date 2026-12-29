# Chapter01.Section01_01_04_04.ProofsSymbolicExponents: 1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_04_04/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.4.4 #5 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution`. Current proof: `OSR.Rubi.rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_real`.
- Review: `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`; `IntegerQ[Multiply[j, Power[GCD[Add[m, 1], n], -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Where j/GCD[m + 1, n] is not an integer, the formula can still hold; RUBI's rule has no such case.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], IGtQ[j, 0], IGtQ[n, 0], IGtQ[Multiply[j, Power[n, -1]], 0], IntegerQ[m]}
result:     With[{Set[g, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[g, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[g, -1]], Multiply[-1, 1]]], ReplaceAll[Pq, Rule[x, Power[x, Multiply[1, Power[g, -1]]]]], Power[Add[Multiply[a, Power[x, Multiply[j, Power[g, -1]]]], Multiply[b, Power[x, Multiply[n, Power[g, -1]]]]], p]], x], x, Power[x, g]]], NeQ[g, 1]]]
```

### 1.1.4.4 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution`. Current proof: `OSR.Rubi.rubi01_01_04_04Rule005XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_complex`.
- Review: `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`; `IntegerQ[Multiply[j, Power[GCD[Add[m, 1], n], -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Where j/GCD[m + 1, n] is not an integer, the formula can still hold; RUBI's rule has no such case.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Pq_, Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, p}, x], PolyQ[Pq, Power[x, n]], Not[IntegerQ[p]], IGtQ[j, 0], IGtQ[n, 0], IGtQ[Multiply[j, Power[n, -1]], 0], IntegerQ[m]}
result:     With[{Set[g, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[g, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[g, -1]], Multiply[-1, 1]]], ReplaceAll[Pq, Rule[x, Power[x, Multiply[1, Power[g, -1]]]]], Power[Add[Multiply[a, Power[x, Multiply[j, Power[g, -1]]]], Multiply[b, Power[x, Multiply[n, Power[g, -1]]]]], p]], x], x, Power[x, g]]], NeQ[g, 1]]]
```
