# Chapter01.Section01_02_01_04Version4_16.ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsReductionsWeakestVersion4_16Rules070To072OfLinearPowerAndSqrtQuadraticAndSqrtLinearByReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.4 #72 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real`.
- Review: `Or[NeQ[a, 0], NeQ[b, 0], NeQ[c, 0]]`; `NeQ[g, 0]`; `NeQ[Add[Multiply[2, m], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #76, `OSR.Rubi.rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (same family).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Power[Sqrt[Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[Multiply[2, m]], GtQ[m, 0]}
result:     Add[Multiply[2, Power[Add[d, Multiply[e, x]], m], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Multiply[g, Add[Multiply[2, m], 3]], -1]], Multiply[-1, 1, Power[Multiply[g, Add[Multiply[2, m], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1], Simp[Add[Multiply[b, d, f], Multiply[2, a, Add[Multiply[e, f, m], Multiply[-1, d, g, Add[m, 1]]]], Multiply[Add[Multiply[2, c, d, f], Multiply[-1, 2, a, e, g], Multiply[b, Add[Multiply[e, f], Multiply[-1, d, g]], Add[Multiply[2, m], 1]]], x], Multiply[-1, Add[Multiply[b, e, g], Multiply[2, c, Add[Multiply[d, g, m], Multiply[-1, e, f, Add[m, 1]]]]], Power[x, 2]]], x]], x]]]
```

### 1.2.1.4 #72 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction`. Current proof: `OSR.Rubi.rubi01_02_01_04Version4_16Rule072LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex`.
- Review: `Or[NeQ[a, 0], NeQ[b, 0], NeQ[c, 0]]`; `NeQ[g, 0]`; `NeQ[Add[Multiply[2, m], 3], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #76, `OSR.Rubi.rubi01_02_01_04Version4_16Rule076LinearPowerTimesSqrtQuadraticOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsReductions` (same family).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Power[Sqrt[Add[f., Multiply[g., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[e, f], Multiply[-1, d, g]], 0], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], IntegerQ[Multiply[2, m]], GtQ[m, 0]}
result:     Add[Multiply[2, Power[Add[d, Multiply[e, x]], m], Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], Power[Multiply[g, Add[Multiply[2, m], 3]], -1]], Multiply[-1, 1, Power[Multiply[g, Add[Multiply[2, m], 3]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[m, Multiply[-1, 1]]], Power[Multiply[Sqrt[Add[f, Multiply[g, x]]], Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], -1], Simp[Add[Multiply[b, d, f], Multiply[2, a, Add[Multiply[e, f, m], Multiply[-1, d, g, Add[m, 1]]]], Multiply[Add[Multiply[2, c, d, f], Multiply[-1, 2, a, e, g], Multiply[b, Add[Multiply[e, f], Multiply[-1, d, g]], Add[Multiply[2, m], 1]]], x], Multiply[-1, Add[Multiply[b, e, g], Multiply[2, c, Add[Multiply[d, g, m], Multiply[-1, e, f, Add[m, 1]]]]], Power[x, 2]]], x]], x]]]
```
