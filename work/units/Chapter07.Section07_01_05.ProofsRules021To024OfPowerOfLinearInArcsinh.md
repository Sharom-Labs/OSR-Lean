# Chapter07.Section07_01_05.ProofsRules021To024OfPowerOfLinearInArcsinh: 7.1.5 u (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_05/ProofsRules021To024OfPowerOfLinearInArcsinh.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 7.1.5 #21 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .gt (.var "d") (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .ne (.var "h") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition d > 0 can't be wider: for every other d ≠ 0, √(d w) = √d √w with w = 1 + c^2 x^2 is false in an open set of x, where the arguments of d and w add up to a number outside (-π, π].
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.4).

```
pattern:    Int[Multiply[Log[Multiply[h., Power[Add[f., Multiply[g., x_]], m.]]], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m}, x], EqQ[e, Multiply[Power[c, 2], d]], GtQ[d, 0], IGtQ[n, 0]}
result:     Add[Multiply[Log[Multiply[h, Power[Add[f, Multiply[g, x]], m]]], Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[d], Add[n, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Asinh[Multiply[c, x]]]], Add[n, 1]], Power[Add[f, Multiply[g, x]], -1]], x]]]]
```
