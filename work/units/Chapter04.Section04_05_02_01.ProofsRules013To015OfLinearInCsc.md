# Chapter04.Section04_05_02_01.ProofsRules013To015OfLinearInCsc: 4.5.2.1 (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_01/ProofsRules013To015OfLinearInCsc.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.5.2.1 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion`. Current proof: `OSR.Rubi.rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[Multiply[a, Sin[e]], b], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.5.2.1 #23, `OSR.Rubi.rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules022To025OfLinearInCscByExpansion` (similarity 0.82).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[a, c], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]], Int[Multiply[Csc[Add[e, Multiply[f, x]]], Add[Multiply[b, c], Multiply[a, d], Multiply[b, d, Csc[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]]
```

### 4.5.2.1 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion`. Current proof: `OSR.Rubi.rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[Multiply[a, Sin[e]], b], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.5.2.1 #23, `OSR.Rubi.rubi04_05_02_01Rule023SqrtOfLinearInCscOverLinearInCscExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules022To025OfLinearInCscByExpansion` (similarity 0.82).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[a, c], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]], Int[Multiply[Csc[Add[e, Multiply[f, x]]], Add[Multiply[b, c], Multiply[a, d], Multiply[b, d, Csc[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]]
```
