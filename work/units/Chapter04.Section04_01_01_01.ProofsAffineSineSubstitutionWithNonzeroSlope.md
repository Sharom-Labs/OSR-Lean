# Chapter04.Section04_01_01_01.ProofsAffineSineSubstitutionWithNonzeroSlope: 4.1.1.1 (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_01_01/ProofsAffineSineSubstitutionWithNonzeroSlope.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.1.1 #35 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope`. Current proof: `OSR.Rubi.rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope_holds_real`.
- Review: `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.1.1 #30, `OSR.Rubi.rubi04_01_01_01Rule030OneOverLinearInSinSubstitutionWhereCosNonzero_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsHalfAngleTangent` (similarity 0.52).
  Reason: The formula holds exactly for these parameters. e(c, d) and d are in denominators of the new integral's substitution and of the result, so without them the formula has no value.

```
pattern:    Int[Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], n_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[Multiply[2, n]]]}
result:     Star[Multiply[Cos[Add[c, Multiply[d, x]]], Power[Multiply[d, Sqrt[Add[1, Sin[Add[c, Multiply[d, x]]]]], Sqrt[Add[1, Multiply[-1, Sin[Add[c, Multiply[d, x]]]]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Multiply[Sqrt[Add[1, x]], Sqrt[Add[1, Multiply[-1, x]]]], -1]], x], x, Sin[Add[c, Multiply[d, x]]]]]
```
