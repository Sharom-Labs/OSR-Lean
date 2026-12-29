# Chapter01.Section01_01_02_02.ProofsRootSubstitutions: 1.1.2.2 (c x)^m (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_02/ProofsRootSubstitutions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.2.2 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_02Rule020SqrtXOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_02Rule020SqrtXOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `GtQ[Multiply[Multiply[-1, b], Power[a, -1]], 0]`; `GtQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value.
- Closest exact range: 1.1.2.2 #18, `OSR.Rubi.rubi01_01_02_02Rule018OneOverProductOfXToThreeHalvesAndFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules018To024WithPowersOfXAndQuadraticBinomial` (similarity 0.65).

```
pattern:    Int[Multiply[Sqrt[x_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], GtQ[Multiply[-1, b, Power[a, -1]], 0], GtQ[a, 0]}
result:     Star[Multiply[-2, Power[Multiply[Sqrt[a], Power[Multiply[-1, b, Power[a, -1]], Multiply[3, Power[4, -1]]]], -1]], Subst[Int[Multiply[Sqrt[Add[1, Multiply[-1, 2, Power[x, 2]]]], Power[Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], -1]], x], x, Multiply[Sqrt[Add[1, Multiply[-1, Sqrt[Multiply[-1, b, Power[a, -1]]], x]]], Power[Sqrt[2], -1]]]]
```
