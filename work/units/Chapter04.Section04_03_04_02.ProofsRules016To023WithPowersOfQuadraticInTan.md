# Chapter04.Section04_03_04_02.ProofsRules016To023WithPowersOfQuadraticInTan: 4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2)

File: `OSR/Rubi/Chapter04/Section04_03_04_02/ProofsRules016To023WithPowersOfQuadraticInTan.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.3.4.2 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion`. Current proof: `OSR.Rubi.rubi04_03_04_02Rule022PowerOfLinearInTanTimesQuadraticInTanOverLinearInTanExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Power[b, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 4.3.4.2 #6, `OSR.Rubi.rubi04_03_04_02Rule006LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionListCopy_holds_real` in `OSR.Rubi.Chapter04.Section04_03_04_02.ProofsRule006LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction` (similarity 0.8).

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., tan[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[B., tan[Add[e., Multiply[f., x_]]]], Multiply[C., Power[tan[Add[e., Multiply[f., x_]]], 2]]], Power[Add[a., Multiply[b., tan[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Power[b, 2]], 0], NeQ[Add[Power[c, 2], Power[d, 2]], 0], Not[GtQ[n, 0]], Not[LeQ[n, -1]]}
result:     Add[Star[Multiply[1, Power[Add[Power[a, 2], Power[b, 2]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Tan[Add[e, Multiply[f, x]]]]], n], Simp[Add[Multiply[b, B], Multiply[a, Add[A, Multiply[-1, C]]], Multiply[Add[Multiply[a, B], Multiply[-1, b, Add[A, Multiply[-1, C]]]], Tan[Add[e, Multiply[f, x]]]]], x]], x]], Star[Multiply[Add[Multiply[A, Power[b, 2]], Multiply[-1, a, b, B], Multiply[Power[a, 2], C]], Power[Add[Power[a, 2], Power[b, 2]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Tan[Add[e, Multiply[f, x]]]]], n], Add[1, Power[Tan[Add[e, Multiply[f, x]]], 2]], Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], -1]], x]]]
```

### 4.3.4.2 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion`. Current proof: `OSR.Rubi.rubi04_03_04_02Rule023PowerOfLinearInTanTimesQuadraticBinomialInTanOverLinearInTanExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Power[b, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.4.2 #7, `OSR.Rubi.rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy_holds_real` in `OSR.Rubi.Chapter04.Section04_03_04_02.ProofsRule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., tan[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[C., Power[tan[Add[e., Multiply[f., x_]]], 2]]], Power[Add[a., Multiply[b., tan[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, C, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Power[b, 2]], 0], NeQ[Add[Power[c, 2], Power[d, 2]], 0], Not[GtQ[n, 0]], Not[LeQ[n, -1]]}
result:     Add[Star[Multiply[1, Power[Add[Power[a, 2], Power[b, 2]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Tan[Add[e, Multiply[f, x]]]]], n], Simp[Add[Multiply[a, Add[A, Multiply[-1, C]]], Multiply[-1, Add[Multiply[A, b], Multiply[-1, b, C]], Tan[Add[e, Multiply[f, x]]]]], x]], x]], Star[Multiply[Add[Multiply[A, Power[b, 2]], Multiply[Power[a, 2], C]], Power[Add[Power[a, 2], Power[b, 2]], -1]], Int[Multiply[Power[Add[c, Multiply[d, Tan[Add[e, Multiply[f, x]]]]], n], Add[1, Power[Tan[Add[e, Multiply[f, x]]], 2]], Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], -1]], x]]]
```
