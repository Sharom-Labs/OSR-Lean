# Chapter04.Section04_01_02_03.ProofsLocallyConstantFactor: 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 4.1.2.3 #37 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex`.
- Review: `IntegerQ[n]`; `NeQ[f, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.3 #7, `OSR.Rubi.rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, p}, x], Not[IntegerQ[m]], IntegerQ[n], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Sin[Add[e, Multiply[f, x]]], p], Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], p]], Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Sin[Add[e, Multiply[f, x]]], Add[n, p]], -1]], x]]
```

### 4.1.2.3 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex`.
- Review: `IntegerQ[m]`; `NeQ[f, 0]`; `NeQ[g, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.3 #7, `OSR.Rubi.rubi04_01_02_03Rule007SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To007WithPowersOfLinearInSinAndSin` (similarity 0.56).

```
pattern:    Int[Multiply[Power[Multiply[g., sin[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], Not[IntegerQ[n]], IntegerQ[m], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Csc[Add[e, Multiply[f, x]]], p], Power[Multiply[g, Sin[Add[e, Multiply[f, x]]]], p]], Int[Multiply[Power[Add[b, Multiply[a, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Power[Csc[Add[e, Multiply[f, x]]], Add[m, p]], -1]], x]]
```

### 4.1.2.3 #38 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting`. Current proof: `OSR.Rubi.rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex`.
- Review: `NeQ[f, 0]`; `NeQ[g, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.2.3 #13, `OSR.Rubi.rubi04_01_02_03Rule013OneOverProductOfSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules008To013WithPowersOfSinAndLinearInSinByExpansion` (similarity 0.55).

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], Not[IntegerQ[m]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], m], Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], m], Power[Power[Add[b, Multiply[a, Csc[Add[e, Multiply[f, x]]]]], m], -1]], Int[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, m]]], Power[Add[b, Multiply[a, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n]], x]]
```
