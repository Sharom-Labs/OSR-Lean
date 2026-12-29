# Chapter01.Section01_02_03_02.ProofsWithPrincipalValuesOfHalfPowers: 1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_02/ProofsWithPrincipalValuesOfHalfPowers.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.2 #24 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule024XPowerOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule024XPowerOverTrinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]], Not[IntegerQ[m]]]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.2.2 #30, `OSR.Rubi.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.79).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], IGtQ[m, 0], GeQ[m, Multiply[n, Power[2, -1]]], LtQ[m, Multiply[3, n, Power[2, -1]]], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[2, -1]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[2, -1]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]]
```

### 1.2.3.2 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule024XPowerOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule024XPowerOverTrinomialExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]], Not[IntegerQ[m]]]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.2.2 #30, `OSR.Rubi.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.79).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], IGtQ[m, 0], GeQ[m, Multiply[n, Power[2, -1]]], LtQ[m, Multiply[3, n, Power[2, -1]]], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[2, -1]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, Power[2, -1]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]]
```

### 1.2.3.2 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule023XPowerOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule023XPowerOverTrinomialExpansion_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]], Not[IntegerQ[m]]]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.2.2 #30, `OSR.Rubi.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], IGtQ[m, 0], GeQ[m, Multiply[3, n, Power[2, -1]]], LtQ[m, Multiply[2, n]], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 3, n, Power[2, -1]]]], Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 3, n, Power[2, -1]]]], Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]]
```

### 1.2.3.2 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule023XPowerOverTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule023XPowerOverTrinomialExpansion_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Or[Or[Not[IntegerQ[n]], IntegerQ[Multiply[n, Power[2, -1]]]], Not[IntegerQ[m]]]`; `NeQ[Rt[Add[Multiply[2, Rt[Multiply[a, Power[c, -1]], 2]], Multiply[Multiply[-1, b], Power[c, -1]]], 2], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The complex HalfPowerOffCut variant also covers odd n off the cut of x. The real PositiveArgument variant also covers odd n for x > 0.
- Closest exact range: 1.2.2.2 #30, `OSR.Rubi.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[Multiply[n, Power[2, -1]], 0], IGtQ[m, 0], GeQ[m, Multiply[3, n, Power[2, -1]]], LtQ[m, Multiply[2, n]], NegQ[Add[Power[b, 2], Multiply[-1, 4, a, c]]]}
result:     With[{Set[q, Rt[Multiply[a, Power[c, -1]], 2]]}, With[{Set[r, Rt[Add[Multiply[2, q], Multiply[-1, b, Power[c, -1]]], 2]]}, Add[Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 3, n, Power[2, -1]]]], Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]], Multiply[-1, Star[Multiply[1, Power[Multiply[2, c, r], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 3, n, Power[2, -1]]]], Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[q, Multiply[-1, r, Power[x, Multiply[n, Power[2, -1]]]], Power[x, n]], -1]], x]]]]]]
```
