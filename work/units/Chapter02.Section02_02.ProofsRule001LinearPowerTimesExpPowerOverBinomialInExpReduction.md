# Chapter02.Section02_02.ProofsRule001LinearPowerTimesExpPowerOverBinomialInExpReduction: 2.2 (c+d x)^m (F^(g (e+f x)))^n (a+b (F^(g (e+f x)))^n)^p

File: `OSR/Rubi/Chapter02/Section02_02/ProofsRule001LinearPowerTimesExpPowerOverBinomialInExpReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 2.2 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction`. Current proof: `OSR.Rubi.rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction_holds_real`.
- Review: `IntegerQ[m]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[g, 0]`; `NeQ[n, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for other m, but over ℝ there may then be no x at which the result has a value.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Power[F_, Multiply[g., Add[e., Multiply[f., x_]]]], n.], Power[Add[a_, Multiply[b., Power[Power[F_, Multiply[g., Add[e., Multiply[f., x_]]]], n.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, n}, x], IGtQ[m, 0]}
result:     Add[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Multiply[b, f, g, n, Log[F]], -1], Log[Add[1, Multiply[b, Power[Power[F, Multiply[g, Add[e, Multiply[f, x]]]], n], Power[a, -1]]]]], Multiply[-1, Star[Multiply[d, m, Power[Multiply[b, f, g, n, Log[F]], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[b, Power[Power[F, Multiply[g, Add[e, Multiply[f, x]]]], n], Power[a, -1]]]]], x]]]]
```

### 2.2 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction`. Current proof: `OSR.Rubi.rubi02_02Rule001LinearPowerTimesExpPowerOverBinomialInExpReduction_holds_complex`.
- Review: `IntegerQ[m]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[f, 0]`; `NeQ[g, 0]`; `NeQ[n, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for other m, but over ℝ there may then be no x at which the result has a value.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Power[F_, Multiply[g., Add[e., Multiply[f., x_]]]], n.], Power[Add[a_, Multiply[b., Power[Power[F_, Multiply[g., Add[e., Multiply[f., x_]]]], n.]]], -1]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, n}, x], IGtQ[m, 0]}
result:     Add[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Multiply[b, f, g, n, Log[F]], -1], Log[Add[1, Multiply[b, Power[Power[F, Multiply[g, Add[e, Multiply[f, x]]]], n], Power[a, -1]]]]], Multiply[-1, Star[Multiply[d, m, Power[Multiply[b, f, g, n, Log[F]], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[b, Power[Power[F, Multiply[g, Add[e, Multiply[f, x]]]], n], Power[a, -1]]]]], x]]]]
```
