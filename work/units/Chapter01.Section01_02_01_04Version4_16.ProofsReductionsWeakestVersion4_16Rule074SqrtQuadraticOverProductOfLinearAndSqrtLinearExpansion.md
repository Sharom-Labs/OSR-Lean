# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.4 #74 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_real`.
- Review: `Or[NeQ[a, 0], NeQ[b, 0], NeQ[c, 0]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #68, `OSR.Rubi.rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules068To069OfLinearPowerAndSqrtLinearByReduction` (similarity 0.84).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Power[Multiply[Add[d., Multiply[e., x_]], Sqrt[Add[f., Multiply[g., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], Power[Power[e, 2], -1], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, x]], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]], x]], Multiply[-1, 1, Power[Power[e, 2], -1], Int[Multiply[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.1.4 #74 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule074SqrtQuadraticOverProductOfLinearAndSqrtLinearExpansion_holds_complex`.
- Review: `Or[NeQ[a, 0], NeQ[b, 0], NeQ[c, 0]]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #68, `OSR.Rubi.rubi01_02_01_04Version4_16Rule068LinearPowerTimesSqrtLinearTimesSqrtQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules068To069OfLinearPowerAndSqrtLinearByReduction` (similarity 0.84).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Power[Multiply[Add[d., Multiply[e., x_]], Sqrt[Add[f., Multiply[g., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]}
result:     Add[Multiply[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], Power[Power[e, 2], -1], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, x]], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]], x]], Multiply[-1, 1, Power[Power[e, 2], -1], Int[Multiply[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1]], x]]]
```
