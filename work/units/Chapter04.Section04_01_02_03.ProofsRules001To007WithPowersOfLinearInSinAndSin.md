# Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin: 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_03/ProofsRules001To007WithPowersOfLinearInSinAndSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.1.2.3 #2 (release), real — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.3 #1, `OSR.Rubi.rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (same family).

```
pattern:    Int[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

### 4.1.2.3 #2 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule002SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.3 #1, `OSR.Rubi.rubi04_01_02_03Rule001SqrtSinTimesSqrtOfLinearInSinOverLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (same family).

```
pattern:    Int[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[d, -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

### 4.1.2.3 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.3 #20, `OSR.Rubi.rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin` (similarity 0.93).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[a, Power[c, -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]], Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[c, g], -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]
```

### 4.1.2.3 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule006SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinExpansion_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[a, Multiply[b, Sin[e]]], 0]]`; `NeQ[g, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.3 #20, `OSR.Rubi.rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin` (similarity 0.93).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[a, Power[c, -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]], Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Multiply[c, g], -1]], Int[Multiply[Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]]
```
