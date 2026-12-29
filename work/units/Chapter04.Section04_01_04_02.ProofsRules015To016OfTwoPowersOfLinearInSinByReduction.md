# Chapter04.Section04_01_04_02.ProofsRules015To016OfTwoPowersOfLinearInSinByReduction: 4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2)

File: `OSR/Rubi/Chapter04/Section04_01_04_02/ProofsRules015To016OfTwoPowersOfLinearInSinByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.4.2 #15 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `EqQ[Multiply[Multiply[m, Add[Add[Multiply[Power[c, 2], C], Multiply[Multiply[Multiply[-1, B], c], d]], Multiply[A, Power[d, 2]]]], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.2 #17, `OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules017To018OfTwoPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, m}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], Not[LtQ[m, Multiply[-1, Power[2, -1]]]], Or[LtQ[n, -1], EqQ[Add[m, n, 2], 0]]}
result:     Add[Multiply[-1, Add[Multiply[Power[c, 2], C], Multiply[-1, B, c, d], Multiply[A, Power[d, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Star[Multiply[1, Power[Multiply[b, d, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Simp[Add[Multiply[A, d, Add[Multiply[a, d, m], Multiply[b, c, Add[n, 1]]]], Multiply[Add[Multiply[c, C], Multiply[-1, B, d]], Add[Multiply[a, c, m], Multiply[b, d, Add[n, 1]]]], Multiply[b, Add[Multiply[d, Add[Multiply[B, c], Multiply[-1, A, d]], Add[m, n, 2]], Multiply[-1, C, Add[Multiply[Power[c, 2], Add[m, 1]], Multiply[Power[d, 2], Add[n, 1]]]]], Sin[Add[e, Multiply[f, x]]]]], x]], x]]]
```

### 4.1.4.2 #15 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[Add[n, 1], 0]`; `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `EqQ[Multiply[Multiply[m, Add[Add[Multiply[Power[c, 2], C], Multiply[Multiply[Multiply[-1, B], c], d]], Multiply[A, Power[d, 2]]]], Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.2 #17, `OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules017To018OfTwoPowersOfLinearInSinByReduction` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n_], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]], Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, C, m}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], Not[LtQ[m, Multiply[-1, Power[2, -1]]]], Or[LtQ[n, -1], EqQ[Add[m, n, 2], 0]]}
result:     Add[Multiply[-1, Add[Multiply[Power[c, 2], C], Multiply[-1, B, c, d], Multiply[A, Power[d, 2]]], Cos[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Power[Multiply[d, f, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Star[Multiply[1, Power[Multiply[b, d, Add[n, 1], Add[Power[c, 2], Multiply[-1, Power[d, 2]]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, 1]], Simp[Add[Multiply[A, d, Add[Multiply[a, d, m], Multiply[b, c, Add[n, 1]]]], Multiply[Add[Multiply[c, C], Multiply[-1, B, d]], Add[Multiply[a, c, m], Multiply[b, d, Add[n, 1]]]], Multiply[b, Add[Multiply[d, Add[Multiply[B, c], Multiply[-1, A, d]], Add[m, n, 2]], Multiply[-1, C, Add[Multiply[Power[c, 2], Add[m, 1]], Multiply[Power[d, 2], Add[n, 1]]]]], Sin[Add[e, Multiply[f, x]]]]], x]], x]]]
```
