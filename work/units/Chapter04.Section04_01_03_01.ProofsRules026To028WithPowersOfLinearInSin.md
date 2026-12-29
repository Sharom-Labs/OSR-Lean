# Chapter04.Section04_01_03_01.ProofsRules026To028WithPowersOfLinearInSin: 4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)

File: `OSR/Rubi/Chapter04/Section04_01_03_01/ProofsRules026To028WithPowersOfLinearInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.3.1 #26 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule026SqrtOfLinearInSinTimesLinearInSinOverSinToThreeHalvesExpansion`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule026SqrtOfLinearInSinTimesLinearInSinOverSinToThreeHalvesExpansion_holds_real`.
- Review: `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[c, Multiply[d, Sin[e]]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with c ^ 2 = d ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.4.2 #24, `OSR.Rubi.rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers` (similarity 0.95).

```
pattern:    Int[Multiply[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Power[Multiply[b., sin[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, A, B}, x], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[B, d, Power[Power[b, 2], -1]], Int[Multiply[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Int[Multiply[Add[Multiply[A, c], Multiply[Add[Multiply[B, c], Multiply[A, d]], Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]
```

### 4.1.3.1 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule026SqrtOfLinearInSinTimesLinearInSinOverSinToThreeHalvesExpansion`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule026SqrtOfLinearInSinTimesLinearInSinOverSinToThreeHalvesExpansion_holds_complex`.
- Review: `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[c, Multiply[d, Sin[e]]], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with c ^ 2 = d ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.4.2 #24, `OSR.Rubi.rubi04_01_04_02Rule024ThreeTrigPowersExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_04_02.ProofsRules022To025OfPowersOfLinearInSinAndThreeTrigPowers` (similarity 0.95).

```
pattern:    Int[Multiply[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Power[Multiply[b., sin[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, A, B}, x], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[B, d, Power[Power[b, 2], -1]], Int[Multiply[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Int[Multiply[Add[Multiply[A, c], Multiply[Add[Multiply[B, c], Multiply[A, d]], Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]
```
