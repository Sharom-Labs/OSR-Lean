# Chapter02.Section02_01.ProofsWithPrincipalValuesOfExponentials: 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p

File: `OSR/Rubi/Chapter02/Section02_01/ProofsWithPrincipalValuesOfExponentials.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 2.1 #7 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi02_01Rule007LinearPowerTimesExpClosedForm`. Current proof: `OSR.Rubi.rubi02_01Rule007LinearPowerTimesExpClosedForm_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[g, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.1 #6, `OSR.Rubi.rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_01.ProofsRule006AndUnreleasedRule014` (similarity 0.5).

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m_], Power[F_, Multiply[g., Add[e., Multiply[f., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{F, c, d, e, f, g, m}, x], Not[IntegerQ[m]]}
result:     Multiply[-1, Power[F, Multiply[g, Add[e, Multiply[-1, c, f, Power[d, -1]]]]], Power[Add[c, Multiply[d, x]], FracPart[m]], Power[Multiply[d, Power[Multiply[-1, f, g, Log[F], Power[d, -1]], Add[IntPart[m], 1]], Power[Multiply[-1, f, g, Log[F], Add[c, Multiply[d, x]], Power[d, -1]], FracPart[m]]], -1], Gamma[Add[m, 1], Multiply[-1, f, g, Log[F], Power[d, -1], Add[c, Multiply[d, x]]]]]
```
