# Chapter04.Section04_01_00_02.ProofsSecantTangentAtRegularHypergeometricOrders: 4.1.0.2 (a trg)^m (b tan)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_02/ProofsSecantTangentAtRegularHypergeometricOrders.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.0.2 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAtRegularHypergeometricOrders`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedFormAtRegularHypergeometricOrders_holds_real`.
- Review: `Or[Not[IntegerQ[Multiply[Add[n, 1], Power[2, -1]]]], GtQ[n, -1]]`; `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[a., sec[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], Not[IntegerQ[Multiply[m, Power[2, -1]]]]}
result:     Multiply[Power[Multiply[a, Sec[Add[e, Multiply[f, x]]]], m], Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Power[Cos[Add[e, Multiply[f, x]]], 2], Multiply[Add[m, n, 1], Power[2, -1]]], Power[Multiply[b, f, Add[n, 1]], -1], Hypergeometric2F1[Multiply[Add[n, 1], Power[2, -1]], Multiply[Add[m, n, 1], Power[2, -1]], Multiply[Add[n, 3], Power[2, -1]], Power[Sin[Add[e, Multiply[f, x]]], 2]]]
```
