# Chapter04.Section04_03_10.ProofsRules015To026WithPowersOfLinearAndLinearInTan: 4.3.10 (c+d x)^m (a+b tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_10/ProofsRules015To026WithPowersOfLinearAndLinearInTan.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.3.10 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion`. Current proof: `OSR.Rubi.rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Power[b, 2]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds if f = 0 and tan e = 0. Over ℝ the condition leaves only a = b = 0.
- Closest exact range: 1.1.3.5 #2, `OSR.Rubi.rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules002To009OfBinomialByExpansion` (similarity 0.71).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[c., Multiply[d., x_]], Power[Sqrt[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0]}
result:     Add[Star[Multiply[1, Power[Multiply[2, a], -1]], Int[Multiply[Add[c, Multiply[d, x]], Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]]], x]], Star[Multiply[a, Power[2, -1]], Int[Multiply[Add[c, Multiply[d, x]], Power[Sec[Add[e, Multiply[f, x]]], 2], Power[Power[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], Multiply[3, Power[2, -1]]], -1]], x]]]
```
