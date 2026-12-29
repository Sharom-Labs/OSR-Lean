# Chapter01.Section01_01_03_04.ProofsReciprocalRoots: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.4 #58 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[e, 0]`; `Or[IntegerQ[n], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[e, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], p], Power[Add[c, Multiply[d, Power[e, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[e, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

### 1.1.3.4 #58 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule058XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `RationalQ[m]`; `NeQ[e, 0]`; `Or[IntegerQ[n], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[e, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], p], Power[Add[c, Multiply[d, Power[e, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[e, x], Multiply[1, Power[g, -1]]], -1]]]]]
```
