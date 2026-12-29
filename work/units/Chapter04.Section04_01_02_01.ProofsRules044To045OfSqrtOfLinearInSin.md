# Chapter04.Section04_01_02_01.ProofsRules044To045OfSqrtOfLinearInSin: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules044To045OfSqrtOfLinearInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.2.1 #44 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_real`.
- Review: `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[c, Multiply[d, Sin[e]]], 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with c ^ 2 = d ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.74).

```
pattern:    Int[Multiply[Sqrt[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[d, Power[b, -1]], Int[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[b, -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]]
```

### 4.1.2.1 #44 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_complex`.
- Review: `NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[c, Multiply[d, Sin[e]]], 0]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with c ^ 2 = d ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.74).

```
pattern:    Int[Multiply[Sqrt[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Add[Star[Multiply[d, Power[b, -1]], Int[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]], Star[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[b, -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]]
```
