# Chapter04.Section04_01_01_01.ProofsSinePowerAtRegularHypergeometricOrders: 4.1.1.1 (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_01_01/ProofsSinePowerAtRegularHypergeometricOrders.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.1.1 #12 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders`. Current proof: `OSR.Rubi.rubi04_01_01_01Rule012SinPowerClosedFormAtRegularHypergeometricOrders_holds_real`.
- Review: `Or[Not[IntegerQ[Multiply[Add[n, 1], Power[2, -1]]]], GtQ[n, -1]]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.1.1 #29, `OSR.Rubi.rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsHalfAngleTangent` (similarity 0.5).
  Reason: The formula holds exactly for these parameters. e(c, d) and d are in denominators of the new integral's substitution and of the result, so without them the formula has no value.

```
pattern:    Int[Power[Multiply[b., sin[Add[c., Multiply[d., x_]]]], n_], x_symbol]
Rubi tests: {FreeQ[{b, c, d, n}, x], Not[IntegerQ[Multiply[2, n]]]}
result:     Multiply[Cos[Add[c, Multiply[d, x]]], Power[Multiply[b, Sin[Add[c, Multiply[d, x]]]], Add[n, 1]], Power[Multiply[b, d, Add[n, 1], Sqrt[Power[Cos[Add[c, Multiply[d, x]]], 2]]], -1], Hypergeometric2F1[Multiply[1, Power[2, -1]], Multiply[Add[n, 1], Power[2, -1]], Multiply[Add[n, 3], Power[2, -1]], Power[Sin[Add[c, Multiply[d, x]]], 2]]]
```
