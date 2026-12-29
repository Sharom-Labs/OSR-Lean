# Chapter04.Section04_01_00_01.ProofsLocallyConstantFactor: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.0.1 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting`. Current proof: `OSR.Rubi.rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting_holds_complex`.
- Review: `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.3 #17, `OSR.Rubi.rubi01_02_01_03Rule017LinearOverProductOfSqrtLinearAndQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_03.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Multiply[a., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Multiply[b., cos[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f}, x]}
result:     Star[Multiply[Sqrt[Sin[Add[Multiply[2, e], Multiply[2, f, x]]]], Power[Multiply[Sqrt[Multiply[a, Sin[Add[e, Multiply[f, x]]]]], Sqrt[Multiply[b, Cos[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[1, Power[Sqrt[Sin[Add[Multiply[2, e], Multiply[2, f, x]]]], -1]], x]]
```
