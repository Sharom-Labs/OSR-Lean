# Chapter04.Section04_05_03_01.ProofsRules039To040WithPowersOfLinearInCscAndCsc: 4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec)

File: `OSR/Rubi/Chapter04/Section04_05_03_01/ProofsRules039To040WithPowersOfLinearInCscAndCsc.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.5.3.1 #40 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_03_01Rule040LinearInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion`. Current proof: `OSR.Rubi.rubi04_05_03_01Rule040LinearInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_real`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[Multiply[a, Sin[e]], b], 0]]`; `NeQ[d, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.5.3.1 #18, `OSR.Rubi.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules018To020OfCscPowerAndLinearInCsc` (similarity 0.74).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs d ≠ 0 as well; integration.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate states that.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[Multiply[d., csc[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, A, B}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[A, Power[a, -1]], Int[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[A, b], Multiply[-1, a, B]], Power[Multiply[a, d], -1]], Int[Multiply[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```

### 4.5.3.1 #40 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_05_03_01Rule040LinearInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion`. Current proof: `OSR.Rubi.rubi04_05_03_01Rule040LinearInCscOverProductOfSqrtCscAndSqrtOfLinearInCscExpansion_holds_complex`.
- Review: `NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `Or[NeQ[f, 0], NeQ[Add[Multiply[a, Sin[e]], b], 0]]`; `NeQ[d, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some parameters with a ^ 2 = b ^ 2: in all samples over ℂ, and over ℝ if the zeros of the radicand lie outside the domain of the integrand.
- Closest exact range: 4.5.3.1 #18, `OSR.Rubi.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules018To020OfCscPowerAndLinearInCsc` (similarity 0.74).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs d ≠ 0 as well; integration.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate states that.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[Multiply[d., csc[Add[e., Multiply[f., x_]]]]], Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f, A, B}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Add[Star[Multiply[A, Power[a, -1]], Int[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[A, b], Multiply[-1, a, B]], Power[Multiply[a, d], -1]], Int[Multiply[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], x]]]]
```
