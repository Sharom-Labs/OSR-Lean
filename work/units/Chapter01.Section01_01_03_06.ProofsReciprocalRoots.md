# Chapter01.Section01_01_03_06.ProofsReciprocalRoots: 1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r

File: `OSR/Rubi/Chapter01/Section01_01_03_06/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.6 #22 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[g, 0]`; `Or[IntegerQ[n], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, p, q, r}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[g, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[c, Multiply[d, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], q], Power[Add[e, Multiply[f, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], r], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[g, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.1.3.6 #22 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_complex`.
- Review: `RationalQ[m]`; `NeQ[g, 0]`; `Or[IntegerQ[n], GtQ[g, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, p, q, r}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[g, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[c, Multiply[d, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], q], Power[Add[e, Multiply[f, Power[g, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], r], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[g, x], Multiply[1, Power[k, -1]]], -1]]]]]
```
