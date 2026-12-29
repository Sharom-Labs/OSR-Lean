# Chapter04.Section04_01_01_03.ProofsLocallyConstantFactor: 4.1.1.3 (g tan)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.1.3 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewriting_holds_complex`.
- Review: `NeQ[f, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.1.3 #13, `OSR.Rubi.rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules011To013OfPowerOfLinearInSin` (similarity 0.57).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Sqrt[Multiply[g., tan[Add[e., Multiply[f., x_]]]]], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Sqrt[Multiply[g, Tan[Add[e, Multiply[f, x]]]]], Power[Sqrt[Sin[Add[e, Multiply[f, x]]]], -1]], Int[Multiply[Sqrt[Sin[Add[e, Multiply[f, x]]]], Power[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```

### 4.1.1.3 #26 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewriting_holds_complex`.
- Review: `NeQ[f, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.1.3 #13, `OSR.Rubi.rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules011To013OfPowerOfLinearInSin` (similarity 0.55).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Multiply[g_, tan[Add[e., Multiply[f., x_]]]]], Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, g}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[Sqrt[Sin[Add[e, Multiply[f, x]]]], Power[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Sqrt[Multiply[g, Tan[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Power[Multiply[Sqrt[Sin[Add[e, Multiply[f, x]]]], Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```
