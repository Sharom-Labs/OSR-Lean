# Chapter04.Section04_01_00_02.ProofsLocallyConstantFactor: 4.1.0.2 (a trg)^m (b tan)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_02/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 4.1.0.2 #28 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting_holds_complex`.
- Review: `IntegerQ[Add[m, n]]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[a., sec[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]}
result:     Star[Multiply[Power[a, Add[m, n]], Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], n], Power[Multiply[Power[Multiply[a, Sec[Add[e, Multiply[f, x]]]], n], Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], n]], -1]], Int[Multiply[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], n], Power[Power[Cos[Add[e, Multiply[f, x]]], Add[m, n]], -1]], x]]
```

### 4.1.0.2 #26 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule026SecOverSqrtTanRewriting`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule026SecOverSqrtTanRewriting_holds_complex`.
- Review: `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.44).

```
pattern:    Int[Multiply[sec[Add[e., Multiply[f., x_]]], Power[Sqrt[Multiply[b., tan[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, e, f}, x]}
result:     Star[Multiply[Sqrt[Sin[Add[e, Multiply[f, x]]]], Power[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Sqrt[Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Sqrt[Sin[Add[e, Multiply[f, x]]]]], -1]], x]]
```

### 4.1.0.2 #27 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule027SqrtTanOverSecRewriting`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule027SqrtTanOverSecRewriting_holds_complex`.
- Review: `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.4).

```
pattern:    Int[Multiply[Sqrt[Multiply[b., tan[Add[e., Multiply[f., x_]]]]], Power[sec[Add[e., Multiply[f., x_]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, e, f}, x]}
result:     Star[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Sqrt[Multiply[b, Tan[Add[e, Multiply[f, x]]]]], Power[Sqrt[Sin[Add[e, Multiply[f, x]]]], -1]], Int[Multiply[Sqrt[Cos[Add[e, Multiply[f, x]]]], Sqrt[Sin[Add[e, Multiply[f, x]]]]], x]]
```
