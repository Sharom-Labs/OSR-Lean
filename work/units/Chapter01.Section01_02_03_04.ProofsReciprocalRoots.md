# Chapter01.Section01_02_03_04.ProofsReciprocalRoots: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.4 #78 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[f, 0]`; `Or[IntegerQ[n], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, p, q}, x], EqQ[n2, Multiply[2, n]], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[f, -1]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Add[a, Multiply[c, Power[f, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[f, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

### 1.2.3.4 #78 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[f, 0]`; `Or[IntegerQ[n], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, p, q}, x], EqQ[n2, Multiply[2, n]], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[f, -1]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Add[a, Multiply[c, Power[f, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[f, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

### 1.2.3.4 #77 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[f, 0]`; `Or[IntegerQ[n], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.82).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[f, -1]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Add[a, Multiply[b, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]], Multiply[c, Power[f, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[f, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

### 1.2.3.4 #77 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[f, 0]`; `Or[IntegerQ[n], GtQ[f, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.82).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]]}, Star[Multiply[-1, g, Power[f, -1]], Subst[Int[Multiply[Power[Add[d, Multiply[e, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]]], q], Power[Add[a, Multiply[b, Power[f, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]], Multiply[c, Power[f, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[f, x], Multiply[1, Power[g, -1]]], -1]]]]]
```
