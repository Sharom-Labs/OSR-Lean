# Chapter04.Section04_01_02_01.ProofsNoCommonDomain: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsNoCommonDomain.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.1.2.1 #78 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.65).

```
pattern:    Int[Multiply[Sqrt[Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Power[Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f}, x], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], NegQ[Multiply[Add[c, d], Power[b, -1]]]}
result:     Star[Multiply[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], -1]], Int[Multiply[Sqrt[Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```

### 4.1.2.1 #89 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.65).

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], NegQ[Multiply[Add[c, d], Power[Add[a, b], -1]]]}
result:     Star[Multiply[Sqrt[Add[Multiply[-1, a], Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[Multiply[-1, a], Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]
```

### 4.1.2.1 #82 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.66).

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Add[c., Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], NegQ[Multiply[Add[a, b], Power[Add[c, d], -1]]]}
result:     Star[Multiply[Sqrt[Add[Multiply[-1, c], Multiply[-1, d, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[Multiply[-1, c], Multiply[-1, d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```

### 4.1.2.1 #87 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.65).

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Sqrt[Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NegQ[Multiply[Add[a, b], Power[d, -1]]]}
result:     Star[Multiply[Sqrt[Multiply[-1, d, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Multiply[d, Sin[Add[e, Multiply[f, x]]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Multiply[-1, d, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```
