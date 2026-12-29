# Chapter04.Section04_01_03_01.ProofsNoCommonDomain: 4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)

File: `OSR/Rubi/Chapter04/Section04_01_03_01/ProofsNoCommonDomain.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.3.1 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting_holds_complex`.
- Review: `EqQ[A, B]`; `NeQ[d, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.3 #20, `OSR.Rubi.rubi04_01_02_03Rule020OneOverProductOfSinAndTwoSqrtsOfLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin` (similarity 0.81).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], EqQ[A, B], NegQ[Multiply[Add[a, b], Power[Add[c, d], -1]]]}
result:     Star[Multiply[Sqrt[Add[Multiply[-1, c], Multiply[-1, d, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[Add[A, Multiply[B, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[Multiply[-1, c], Multiply[-1, d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]
```

### 4.1.3.1 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting_holds_complex`.
- Review: `EqQ[A, B]`; `NeQ[b, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.3 #7, `OSR.Rubi.rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (similarity 0.81).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Power[Multiply[b., sin[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, A, B}, x], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], EqQ[A, B], NegQ[Multiply[Add[c, d], Power[b, -1]]]}
result:     Star[Multiply[-1, Sqrt[Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1]], Int[Multiply[Add[A, Multiply[B, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Power[Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]]], -1]], x]]
```
