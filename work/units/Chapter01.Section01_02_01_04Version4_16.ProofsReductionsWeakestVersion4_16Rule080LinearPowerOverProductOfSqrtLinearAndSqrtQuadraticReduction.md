# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.4 #80 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_real`.
- Review: `NeQ[g, 0]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, m], -1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #88, `OSR.Rubi.rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction` (similarity 0.94).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Multiply[Sqrt[Add[f., Multiply[g., x_]]], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[Multiply[2, m]], GeQ[m, 2]}
result:     Add[Multiply[2, Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Multiply[c, g, Add[Multiply[2, m], Multiply[-1, 1]]], -1]], Multiply[-1, 1, Power[Multiply[c, g, Add[Multiply[2, m], Multiply[-1, 1]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 3]]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1], Simp[Add[Multiply[b, d, Power[e, 2], f], Multiply[a, Power[e, 2], Add[Multiply[d, g], Multiply[2, e, f, Add[m, Multiply[-1, 2]]]]], Multiply[-1, c, Power[d, 3], g, Add[Multiply[2, m], Multiply[-1, 1]]], Multiply[e, Add[Multiply[e, Add[Multiply[2, b, d, g], Multiply[e, Add[Multiply[b, f], Multiply[a, g]], Add[Multiply[2, m], Multiply[-1, 3]]]]], Multiply[c, d, Add[Multiply[2, e, f], Multiply[-1, 3, d, g, Add[Multiply[2, m], Multiply[-1, 1]]]]]], x], Multiply[2, Power[e, 2], Add[Multiply[c, e, f], Multiply[-1, 3, c, d, g], Multiply[b, e, g]], Add[m, Multiply[-1, 1]], Power[x, 2]]], x]], x]]]
```

### 1.2.1.4 #80 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule080LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction_holds_complex`.
- Review: `NeQ[g, 0]`; `NeQ[c, 0]`; `NeQ[Add[Multiply[2, m], -1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #88, `OSR.Rubi.rubi01_02_01_04Version4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rule088LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction` (similarity 0.94).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Multiply[Sqrt[Add[f., Multiply[g., x_]]], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[Multiply[2, m]], GeQ[m, 2]}
result:     Add[Multiply[2, Power[e, 2], Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 2]]], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Multiply[c, g, Add[Multiply[2, m], Multiply[-1, 1]]], -1]], Multiply[-1, 1, Power[Multiply[c, g, Add[Multiply[2, m], Multiply[-1, 1]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 3]]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1], Simp[Add[Multiply[b, d, Power[e, 2], f], Multiply[a, Power[e, 2], Add[Multiply[d, g], Multiply[2, e, f, Add[m, Multiply[-1, 2]]]]], Multiply[-1, c, Power[d, 3], g, Add[Multiply[2, m], Multiply[-1, 1]]], Multiply[e, Add[Multiply[e, Add[Multiply[2, b, d, g], Multiply[e, Add[Multiply[b, f], Multiply[a, g]], Add[Multiply[2, m], Multiply[-1, 3]]]]], Multiply[c, d, Add[Multiply[2, e, f], Multiply[-1, 3, d, g, Add[Multiply[2, m], Multiply[-1, 1]]]]]], x], Multiply[2, Power[e, 2], Add[Multiply[c, e, f], Multiply[-1, 3, c, d, g], Multiply[b, e, g]], Add[m, Multiply[-1, 1]], Power[x, 2]]], x]], x]]]
```
