# Chapter04.Section04_05_02_02.ProofsRules021To025WithPowersOfCscAndLinearInCscByExpansion: 4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_02/ProofsRules021To025WithPowersOfCscAndLinearInCscByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.5.2.2 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion`. Current proof: `OSR.Rubi.rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[Multiply[a, Sin[e]], b], 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.5.2.2 #36, `OSR.Rubi.rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules030To037WithPowersOfCscAndLinearInCsc` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[d, -1]], Int[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

### 4.5.2.2 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion`. Current proof: `OSR.Rubi.rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[Multiply[a, Sin[e]], b], 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.5.2.2 #36, `OSR.Rubi.rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules030To037WithPowersOfCscAndLinearInCsc` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[d, -1]], Int[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```
