# Chapter02.Section02_01.ProofsRules004To007OfExpInClosedForm: 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p

File: `OSR/Rubi/Chapter02/Section02_01/ProofsRules004To007OfExpInClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 2.1 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi02_01Rule004ExpOverLinearClosedForm`. Current proof: `OSR.Rubi.rubi02_01Rule004ExpOverLinearClosedForm_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[f, 0]`; `NeQ[g, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.1 #6, `OSR.Rubi.rubi02_01Rule006ExpOverSqrtLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_01.ProofsRule006AndUnreleasedRule014` (similarity 0.74).

```
pattern:    Int[Multiply[Power[F_, Multiply[g., Add[e., Multiply[f., x_]]]], Power[Add[c., Multiply[d., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{F, c, d, e, f, g}, x], Not[TrueQ[$UseGamma]]}
result:     Multiply[Power[F, Multiply[g, Add[e, Multiply[-1, c, f, Power[d, -1]]]]], Power[d, -1], ExpIntegralEi[Multiply[f, g, Add[c, Multiply[d, x]], Log[F], Power[d, -1]]]]
```
