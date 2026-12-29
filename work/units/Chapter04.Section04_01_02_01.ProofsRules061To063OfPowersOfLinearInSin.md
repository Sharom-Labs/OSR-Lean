# Chapter04.Section04_01_02_01.ProofsRules061To063OfPowersOfLinearInSin: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules061To063OfPowersOfLinearInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.2.1 #63 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_real`.
- Review: `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[c, Multiply[d, Sin[e]]], 0]]`; `NeQ[Add[a, Multiply[-1, b]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with c ^ 2 = d ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.1 #58, `OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Power[Power[Add[a., Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[Add[c, Multiply[-1, d]], Power[Add[a, Multiply[-1, b]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Add[a, Multiply[-1, b]], -1]], Int[Multiply[Add[1, Sin[Add[e, Multiply[f, x]]]], Power[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]]]
```

### 4.1.2.1 #63 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_complex`.
- Review: `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[c, Multiply[d, Sin[e]]], 0]]`; `NeQ[Add[a, Multiply[-1, b]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with c ^ 2 = d ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.1 #58, `OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Power[Power[Add[a., Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[Add[c, Multiply[-1, d]], Power[Add[a, Multiply[-1, b]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Add[a, Multiply[-1, b]], -1]], Int[Multiply[Add[1, Sin[Add[e, Multiply[f, x]]]], Power[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]]]
```
