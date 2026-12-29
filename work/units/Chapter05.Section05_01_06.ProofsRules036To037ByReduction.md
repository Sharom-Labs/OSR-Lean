# Chapter05.Section05_01_06.ProofsRules036To037ByReduction: 5.1.6 Miscellaneous inverse sine

File: `OSR/Rubi/Chapter05/Section05_01_06/ProofsRules036To037ByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 5.1.6 #37 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Multiply[Power[b, 2], c], 1]`; `Or[NeQ[a, 0], OffCut[Multiply[Power[b, 2], d]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.6 #35, `OSR.Rubi.rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_06.ProofsRules028To035BySubstitution` (similarity 0.3).

```
pattern:    Int[Acos[Add[Multiply[a., Power[x_, 2]], Multiply[b., Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Multiply[Power[b, 2], c], 1]}
result:     Add[Multiply[x, Acos[Add[Multiply[a, Power[x, 2]], Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]], Star[Multiply[x, Sqrt[Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]], Power[Sqrt[Multiply[-1, Power[x, 2], Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]], -1]], Int[Multiply[x, Add[Multiply[b, d], Multiply[2, a, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]], Power[Multiply[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], Sqrt[Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]], -1]], x]]]
```

### 5.1.6 #36 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Multiply[Power[b, 2], c], 1]`; `Or[NeQ[a, 0], OffCut[Multiply[Power[b, 2], d]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.6 #34, `OSR.Rubi.rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_06.ProofsRules028To035BySubstitution` (similarity 0.3).

```
pattern:    Int[Asin[Add[Multiply[a., Power[x_, 2]], Multiply[b., Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Multiply[Power[b, 2], c], 1]}
result:     Add[Multiply[x, Asin[Add[Multiply[a, Power[x, 2]], Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]], Multiply[-1, Star[Multiply[x, Sqrt[Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]], Power[Sqrt[Multiply[-1, Power[x, 2], Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]], -1]], Int[Multiply[x, Add[Multiply[b, d], Multiply[2, a, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]], Power[Multiply[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], Sqrt[Add[Multiply[Power[b, 2], d], Multiply[Power[a, 2], Power[x, 2]], Multiply[2, a, b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]], -1]], x]]]]
```
