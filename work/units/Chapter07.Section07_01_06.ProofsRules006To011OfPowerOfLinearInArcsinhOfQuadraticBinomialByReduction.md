# Chapter07.Section07_01_06.ProofsRules006To011OfPowerOfLinearInArcsinhOfQuadraticBinomialByReduction: 7.1.6 Miscellaneous inverse hyperbolic sine

File: `OSR/Rubi/Chapter07/Section07_01_06/ProofsRules006To011OfPowerOfLinearInArcsinhOfQuadraticBinomialByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.1.6 #11 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Power[c, 2], -1]`; `NeQ[Add[n, 1], 0]`; `NeQ[Add[n, 2], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #7, `OSR.Rubi.rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules007To010InClosedForm` (similarity 0.56).

```
pattern:    Int[Power[Add[a., Multiply[b., Asinh[Add[c_, Multiply[d., Power[x_, 2]]]]]], n_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[c, 2], -1], LtQ[n, -1], NeQ[n, -2]}
result:     Add[Multiply[-1, x, Power[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], Add[n, 2]], Power[Multiply[4, Power[b, 2], Add[n, 1], Add[n, 2]], -1]], Multiply[Sqrt[Add[Multiply[2, c, d, Power[x, 2]], Multiply[Power[d, 2], Power[x, 4]]]], Power[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], Add[n, 1]], Power[Multiply[2, b, d, Add[n, 1], x], -1]], Star[Multiply[1, Power[Multiply[4, Power[b, 2], Add[n, 1], Add[n, 2]], -1]], Int[Power[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], Add[n, 2]], x]]]
```

### 7.1.6 #6 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReduction_holds_complex`.
- Review: `EqQ[Power[c, 2], -1]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #7, `OSR.Rubi.rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules007To010InClosedForm` (similarity 0.54).

```
pattern:    Int[Power[Add[a., Multiply[b., Asinh[Add[c_, Multiply[d., Power[x_, 2]]]]]], n_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d}, x], EqQ[Power[c, 2], -1], GtQ[n, 1]}
result:     Add[Multiply[x, Power[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], n]], Multiply[-1, 2, b, n, Sqrt[Add[Multiply[2, c, d, Power[x, 2]], Multiply[Power[d, 2], Power[x, 4]]]], Power[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], Add[n, Multiply[-1, 1]]], Power[Multiply[d, x], -1]], Star[Multiply[4, Power[b, 2], n, Add[n, Multiply[-1, 1]]], Int[Power[Add[a, Multiply[b, Asinh[Add[c, Multiply[d, Power[x, 2]]]]]], Add[n, Multiply[-1, 2]]], x]]]
```
