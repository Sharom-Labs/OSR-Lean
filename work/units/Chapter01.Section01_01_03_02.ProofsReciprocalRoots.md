# Chapter01.Section01_01_03_02.ProofsReciprocalRoots: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.3.2 #76 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], ILtQ[Multiply[2, n], 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[c, -1]], Subst[Int[Multiply[Power[Add[a1, Multiply[b1, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[a2, Multiply[b2, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.1.3.2 #76 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], ILtQ[Multiply[2, n], 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[c, -1]], Subst[Int[Multiply[Power[Add[a1, Multiply[b1, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Add[a2, Multiply[b2, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.1.3.2 #75 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_real`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.1.3.2 #75 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_complex`.
- Review: `RationalQ[m]`; `NeQ[c, 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[c, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[c, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[c, x], Multiply[1, Power[k, -1]]], -1]]]]]
```
