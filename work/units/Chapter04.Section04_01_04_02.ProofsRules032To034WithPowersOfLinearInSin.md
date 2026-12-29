# Chapter04.Section04_01_04_02.ProofsRules032To034WithPowersOfLinearInSin: 4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2)

File: `OSR/Rubi/Chapter04/Section04_01_04_02/ProofsRules032To034WithPowersOfLinearInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.4.2 #32 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.4.2 #24, `OSR.Rubi.rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers` (similarity 0.76).

```
pattern:    Int[Multiply[Add[A., Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]], Power[Multiply[Sqrt[Add[a., Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, C}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[C, Power[Multiply[b, d], -1]], Int[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], x]], Multiply[-1, Star[Multiply[1, Power[Multiply[b, d], -1]], Int[Multiply[Simp[Add[Multiply[a, c, C], Multiply[-1, A, b, d], Multiply[Add[Multiply[b, c, C], Multiply[a, C, d]], Sin[Add[e, Multiply[f, x]]]]], x], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

### 4.1.4.2 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy`. Current proof: `OSR.Rubi.rubi04_01_04_02Rule032QuadraticBinomialInSinOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionSourceCopy_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.4.2 #24, `OSR.Rubi.rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers` (similarity 0.76).

```
pattern:    Int[Multiply[Add[A., Multiply[C., Power[sin[Add[e., Multiply[f., x_]]], 2]]], Power[Multiply[Sqrt[Add[a., Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, C}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[C, Power[Multiply[b, d], -1]], Int[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], x]], Multiply[-1, Star[Multiply[1, Power[Multiply[b, d], -1]], Int[Multiply[Simp[Add[Multiply[a, c, C], Multiply[-1, A, b, d], Multiply[Add[Multiply[b, c, C], Multiply[a, C, d]], Sin[Add[e, Multiply[f, x]]]]], x], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```
