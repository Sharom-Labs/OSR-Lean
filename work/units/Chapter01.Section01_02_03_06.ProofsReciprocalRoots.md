# Chapter01.Section01_02_03_06.ProofsReciprocalRoots: 1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_06/ProofsReciprocalRoots.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.6 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[d, 0]`; `Or[IntegerQ[n], GtQ[d, 0]]`; `Defined[Expon[Pq, x]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Px_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Px, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]], Set[q, Expon[Px, x]]}, Star[Multiply[-1, g, Power[d, -1]], Subst[Int[Multiply[ExpandToSum[Multiply[Power[x, Multiply[g, q]], ReplaceAll[Px, Rule[x, Multiply[Power[d, -1], Power[x, Multiply[-1, g]]]]]], x], Power[Add[a, Multiply[b, Power[d, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]], Multiply[c, Power[d, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, q, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[d, x], Multiply[1, Power[g, -1]]], -1]]]]]
```

### 1.2.3.6 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `RationalQ[m]`; `NeQ[d, 0]`; `Or[IntegerQ[n], GtQ[d, 0]]`; `Defined[Expon[Pq, x]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Px_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Px, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[g, Denominator[m]], Set[q, Expon[Px, x]]}, Star[Multiply[-1, g, Power[d, -1]], Subst[Int[Multiply[ExpandToSum[Multiply[Power[x, Multiply[g, q]], ReplaceAll[Px, Rule[x, Multiply[Power[d, -1], Power[x, Multiply[-1, g]]]]]], x], Power[Add[a, Multiply[b, Power[d, Multiply[-1, n]], Power[x, Multiply[-1, g, n]]], Multiply[c, Power[d, Multiply[-2, n]], Power[x, Multiply[-2, g, n]]]], p], Power[Power[x, Add[Multiply[g, Add[m, q, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[d, x], Multiply[1, Power[g, -1]]], -1]]]]]
```
