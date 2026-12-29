# Chapter01.Section01_02_03_02.ProofsReciprocalRoots: 1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_02/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.2 #28 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule028XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule028XPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[d, 0]`; `Or[IntegerQ[n], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.3 #43, `OSR.Rubi.rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.77).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[d, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]], Multiply[c, Power[d, Multiply[-2, n]], Power[x, Multiply[-2, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[d, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.2.3.2 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule028XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule028XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[d, 0]`; `Or[IntegerQ[n], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For an irrational exponent the denominator k has no meaning. Where neither n is an integer nor the factor in front of x is positive, the formula can fail.
- Closest exact range: 1.1.3.3 #43, `OSR.Rubi.rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.77).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[d, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[d, Multiply[-1, n]], Power[x, Multiply[-1, k, n]]], Multiply[c, Power[d, Multiply[-2, n]], Power[x, Multiply[-2, k, n]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[d, x], Multiply[1, Power[k, -1]]], -1]]]]]
```
