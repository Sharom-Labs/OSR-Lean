# Chapter04.Section04_03_02_03.ProofsLocallyConstantFactor: 4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_02_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.3.2.3 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting`. Current proof: `OSR.Rubi.rubi04_03_02_03Rule007TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_complex`.
- Review: `IntegerQ[m]`; `NeQ[f, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.3.2.1 #24, `OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction` (similarity 0.64).

```
pattern:    Int[Multiply[Power[Multiply[g., tan[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., cot[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], Not[IntegerQ[n]], IntegerQ[m], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Cot[Add[e, Multiply[f, x]]], p], Power[Multiply[g, Tan[Add[e, Multiply[f, x]]]], p]], Int[Multiply[Power[Add[b, Multiply[a, Cot[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Cot[Add[e, Multiply[f, x]]]]], n], Power[Power[Cot[Add[e, Multiply[f, x]]], Add[m, p]], -1]], x]]
```
