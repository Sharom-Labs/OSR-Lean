# Chapter04.Section04_01_03_01.ProofsRules002To004WithPowersOfLinearInSin: 4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)

File: `OSR/Rubi/Chapter04/Section04_01_03_01/ProofsRules002To004WithPowersOfLinearInSin.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.3.1 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some other parameters with m = 0 or f = 0.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], Not[And[IntegerQ[n], Or[Or[And[LtQ[m, 0], GtQ[n, 0]], LtQ[0, n, m]], LtQ[m, n, 0]]]]}
result:     Star[Multiply[Power[a, m], Power[c, m]], Int[Multiply[Power[Cos[Add[e, Multiply[f, x]]], Multiply[2, m]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]], Add[A, Multiply[B, Sin[Add[e, Multiply[f, x]]]]]], x]]
```

### 4.1.3.1 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting`. Current proof: `OSR.Rubi.rubi04_01_03_01Rule002TwoPowersOfLinearInSinTimesLinearInSinRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `IntegerQ[m]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula also holds for some other parameters with m = 0 or f = 0.
- Closest exact range: 4.1.2.1 #18, `OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules018To019OfLinearInSin` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]], n.], Add[A., Multiply[B., sin[Add[e., Multiply[f., x_]]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, A, B, n}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[m], Not[And[IntegerQ[n], Or[Or[And[LtQ[m, 0], GtQ[n, 0]], LtQ[0, n, m]], LtQ[m, n, 0]]]]}
result:     Star[Multiply[Power[a, m], Power[c, m]], Int[Multiply[Power[Cos[Add[e, Multiply[f, x]]], Multiply[2, m]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Add[n, Multiply[-1, m]]], Add[A, Multiply[B, Sin[Add[e, Multiply[f, x]]]]]], x]]
```
