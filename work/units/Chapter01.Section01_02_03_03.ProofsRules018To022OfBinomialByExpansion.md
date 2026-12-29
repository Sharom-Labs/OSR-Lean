# Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsRules018To022OfBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.3 #19 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule019BinomialOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `Defined[Power[Multiply[a, Power[c, -1]], Power[4, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (same family).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[a_, Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], PosQ[Multiply[a, c]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 4]]}, Add[Star[Multiply[1, Power[Multiply[2, Sqrt[2], c, Power[q, 3]], -1]], Int[Multiply[Add[Multiply[Sqrt[2], d, q], Multiply[-1, Add[d, Multiply[-1, e, Power[q, 2]]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[Power[q, 2], Multiply[-1, Sqrt[2], q, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Star[Multiply[1, Power[Multiply[2, Sqrt[2], c, Power[q, 3]], -1]], Int[Multiply[Add[Multiply[Sqrt[2], d, q], Multiply[Add[d, Multiply[-1, e, Power[q, 2]]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[Power[q, 2], Multiply[Sqrt[2], q, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]
```

### 1.2.3.3 #19 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_03_03Rule019BinomialOverBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]]`; `Defined[Power[Multiply[a, Power[c, -1]], Power[4, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (same family).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[a_, Multiply[c., Power[x_, n2_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], PosQ[Multiply[a, c]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 4]]}, Add[Star[Multiply[1, Power[Multiply[2, Sqrt[2], c, Power[q, 3]], -1]], Int[Multiply[Add[Multiply[Sqrt[2], d, q], Multiply[-1, Add[d, Multiply[-1, e, Power[q, 2]]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[Power[q, 2], Multiply[-1, Sqrt[2], q, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Star[Multiply[1, Power[Multiply[2, Sqrt[2], c, Power[q, 3]], -1]], Int[Multiply[Add[Multiply[Sqrt[2], d, q], Multiply[Add[d, Multiply[-1, e, Power[q, 2]]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[Power[q, 2], Multiply[Sqrt[2], q, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]
```
