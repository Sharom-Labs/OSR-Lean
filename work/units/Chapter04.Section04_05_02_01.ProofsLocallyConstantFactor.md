# Chapter04.Section04_05_02_01.ProofsLocallyConstantFactor: 4.5.2.1 (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.5.2.1 #41 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting`. Current proof: `OSR.Rubi.rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting_holds_complex`.
- Review: `IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]`; `IntegerQ[Add[n, Multiply[1, Power[2, -1]]]]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.2.1 #2, `OSR.Rubi.rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules002To005WithPowersOfLinearInCsc` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[Add[m, Multiply[1, Power[2, -1]]]], IntegerQ[Add[n, Multiply[1, Power[2, -1]]]], LeQ[-2, Add[m, n], 0]}
result:     Star[Multiply[Sqrt[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Sin[Add[e, Multiply[f, x]]], Add[m, n]], -1]], x]]
```

### 4.5.2.1 #42 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting`. Current proof: `OSR.Rubi.rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewriting_holds_complex`.
- Review: `EqQ[Add[m, n], 0]`; `NeQ[f, 0]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.5.2.1 #2, `OSR.Rubi.rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules002To005WithPowersOfLinearInCsc` (same family).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[m, n], 0], Not[IntegerQ[Multiply[2, m]]]}
result:     Star[Multiply[Power[Sin[Add[e, Multiply[f, x]]], Add[m, n]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Sin[Add[e, Multiply[f, x]]], Simplify[Add[m, n]]], -1]], x]]
```
