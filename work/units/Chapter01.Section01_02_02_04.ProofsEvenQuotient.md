# Chapter01.Section01_02_02_04.ProofsEvenQuotient: 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_04/ProofsEvenQuotient.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.4 #103 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_04Rule103XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule103XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[Multiply[m, Power[2, -1]]]`; `GtQ[Multiply[m, Power[2, -1]], 0]`; `IntegerQ[q]`; `GtQ[q, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #93, `OSR.Rubi.rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.52).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], IGtQ[q, 1], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[f, Coeff[PolynomialRemainder[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, 2]]], q]], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 0]], Set[g, Coeff[PolynomialRemainder[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, 2]]], q]], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 2]]}, Add[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Add[Multiply[a, b, g], Multiply[-1, f, Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[-1, c, Add[Multiply[b, f], Multiply[-1, 2, a, g]], Power[x, 2]]], Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Simp[ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]], PolynomialQuotient[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, 2]]], q]], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x]], Multiply[Power[b, 2], f, Add[Multiply[2, p], 3]], Multiply[-1, 2, a, c, f, Add[Multiply[4, p], 5]], Multiply[-1, a, b, g], Multiply[c, Add[Multiply[4, p], 7], Add[Multiply[b, f], Multiply[-1, 2, a, g]], Power[x, 2]]], x], x]], x]]]]
```

### 1.2.2.4 #103 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_04Rule103XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule103XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `IntegerQ[Multiply[m, Power[2, -1]]]`; `GtQ[Multiply[m, Power[2, -1]], 0]`; `IntegerQ[q]`; `GtQ[q, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #93, `OSR.Rubi.rubi01_02_02_04Rule093XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.52).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[p, -1], IGtQ[q, 1], IGtQ[Multiply[m, Power[2, -1]], 0]}
result:     With[{Set[f, Coeff[PolynomialRemainder[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, 2]]], q]], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 0]], Set[g, Coeff[PolynomialRemainder[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, 2]]], q]], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x], x, 2]]}, Add[Multiply[x, Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Add[Multiply[a, b, g], Multiply[-1, f, Add[Power[b, 2], Multiply[-1, 2, a, c]]], Multiply[-1, c, Add[Multiply[b, f], Multiply[-1, 2, a, g]], Power[x, 2]]], Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Star[Multiply[1, Power[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], Add[p, 1]], Simp[ExpandToSum[Add[Multiply[2, a, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]], PolynomialQuotient[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, 2]]], q]], Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], x]], Multiply[Power[b, 2], f, Add[Multiply[2, p], 3]], Multiply[-1, 2, a, c, f, Add[Multiply[4, p], 5]], Multiply[-1, a, b, g], Multiply[c, Add[Multiply[4, p], 7], Add[Multiply[b, f], Multiply[-1, 2, a, g]], Power[x, 2]]], x], x]], x]]]]
```
