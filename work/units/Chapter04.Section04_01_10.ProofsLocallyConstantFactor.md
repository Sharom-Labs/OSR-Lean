# Chapter04.Section04_01_10.ProofsLocallyConstantFactor: 4.1.10 (c+d x)^m (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_10/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.10 #24 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_10Rule024LinearPowerTimesPowerOfLinearInSinRewriting_holds_complex`.
- Review: `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]`; `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.10 #13, `OSR.Rubi.rubi04_01_10Rule013LinearPowerTimesSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_10.ProofsRules013To018OfLinearPowerAndSinPower` (similarity 0.51).
  Reason: The rule contains the imaginary unit, so it is stated only over ℂ.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]], Or[GtQ[n, 0], IGtQ[m, 0]]}
result:     Star[Multiply[Power[Multiply[2, a], IntPart[n]], Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], FracPart[n]], Power[Power[Sin[Add[Multiply[e, Power[2, -1]], Multiply[a, Pi, Power[Multiply[4, b], -1]], Multiply[f, x, Power[2, -1]]]], Multiply[2, FracPart[n]]], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Sin[Add[Multiply[e, Power[2, -1]], Multiply[a, Pi, Power[Multiply[4, b], -1]], Multiply[f, x, Power[2, -1]]]], Multiply[2, n]]], x]]
```
