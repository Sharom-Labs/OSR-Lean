# Chapter01.Section01_02_03_01.ProofsWithPrincipalValuesOfHalfPowers: 1.2.3.1 (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_01/ProofsWithPrincipalValuesOfHalfPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.1 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_01Rule006OneOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `NeQ[Rt[Multiply[a, Power[c, -1]], 2], 0]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.2.2 #30, `OSR.Rubi.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.8).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[r, Multiply[-1, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[r, Power[x, Multiply[n, Power[2, -1]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]
```

### 1.2.3.1 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_01Rule006OneOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_01Rule006OneOverTrinomialExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `NeQ[Rt[Multiply[a, Power[c, -1]], 2], 0]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.78).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[r, Multiply[-1, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[r, Power[x, Multiply[n, Power[2, -1]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]
```
