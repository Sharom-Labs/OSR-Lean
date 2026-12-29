# Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesOfHalfPowers: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsWithPrincipalValuesOfHalfPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.3 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule027BinomialOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `NeQ[Rt[Multiply[a, Power[c, -1]], 2], 0]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.3.3 #20, `OSR.Rubi.rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.68).

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[Multiply[d, r], Multiply[-1, Add[d, Multiply[-1, e, q]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[Multiply[d, r], Multiply[Add[d, Multiply[-1, e, q]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]
```

### 1.2.3.3 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule027BinomialOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `NeQ[Rt[Multiply[a, Power[c, -1]], 2], 0]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.3.3 #20, `OSR.Rubi.rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.68).

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[Multiply[d, r], Multiply[-1, Add[d, Multiply[-1, e, q]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Star[Multiply[1, Power[Multiply[2, c, q, r], -1]], Int[Multiply[Add[Multiply[d, r], Multiply[Add[d, Multiply[-1, e, q]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]
```
