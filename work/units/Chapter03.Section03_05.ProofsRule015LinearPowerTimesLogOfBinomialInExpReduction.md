# Chapter03.Section03_05.ProofsRule015LinearPowerTimesLogOfBinomialInExpReduction: 3.5 Miscellaneous logarithms

File: `OSR/Rubi/Chapter03/Section03_05/ProofsRule015LinearPowerTimesLogOfBinomialInExpReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 3.5 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction`. Current proof: `OSR.Rubi.rubi03_05Rule015LinearPowerTimesLogOfBinomialInExpReduction_holds_complex`.
- Review: `NeQ[m, -1]`; `NeQ[g, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[F, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.5 #7, `OSR.Rubi.rubi01_02_01_05Version4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_05Version4_16.ProofsVersion4_16Rule007QuadraticBinomialPowerTimesQuadraticPowerReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Power[Add[f., Multiply[g., x_]], m.], Log[Add[d_, Multiply[e., Power[Power[F_, Multiply[c., Add[a., Multiply[b., x_]]]], n.]]]]], x_symbol]
Rubi tests: {FreeQ[{F, a, b, c, d, e, f, g, n}, x], GtQ[m, 0], NeQ[d, 1]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], Add[m, 1]], Log[Add[d, Multiply[e, Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]], Power[Multiply[g, Add[m, 1]], -1]], Multiply[-1, Power[Add[f, Multiply[g, x]], Add[m, 1]], Log[Add[1, Multiply[e, Power[d, -1], Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]], Power[Multiply[g, Add[m, 1]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], m], Log[Add[1, Multiply[e, Power[d, -1], Power[Power[F, Multiply[c, Add[a, Multiply[b, x]]]], n]]]]], x]]
```
