# Chapter04.Section04_01_00_01.ProofsRule030SinPowerTimesCscPowerRewriting: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsRule030SinPowerTimesCscPowerRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.0.1 #30 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_01Rule030SinPowerTimesCscPowerRewriting`. Current proof: `OSR.Rubi.rubi04_01_00_01Rule030SinPowerTimesCscPowerRewriting_holds_real`.
- Review: `Or[IntegerQ[n], Or[Not[IntegerQ[m]], GtQ[Multiply[a, b], 0]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.4.1 #5, `OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRules004To005OfSinPowerAndQuadraticBinomialInSin` (similarity 0.65).
  Reason: If a power with an integer exponent also has its usual value at base 0, the rule needs b ≠ 0 as well; integration.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate states that.

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., csc[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], Not[IntegerQ[m]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Multiply[a, b], IntPart[n]], Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], FracPart[n]], Power[Multiply[b, Csc[Add[e, Multiply[f, x]]]], FracPart[n]]], Int[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[m, Multiply[-1, n]]], x]]
```
