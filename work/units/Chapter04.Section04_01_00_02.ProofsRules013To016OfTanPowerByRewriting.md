# Chapter04.Section04_01_00_02.ProofsRules013To016OfTanPowerByRewriting: 4.1.0.2 (a trg)^m (b tan)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_02/ProofsRules013To016OfTanPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 4.1.0.2 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[n], GtQ[Multiply[a, b], 0]]`; `Or[IntegerQ[n], Not[IntegerQ[m]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], Not[IntegerQ[n]]}
result:     Star[Multiply[a, Power[Cos[Add[e, Multiply[f, x]]], Add[n, 1]], Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Multiply[b, Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[n, 1]]], -1]], Int[Multiply[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[m, n]], Power[Power[Cos[Add[e, Multiply[f, x]]], n], -1]], x]]
```

### 4.1.0.2 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[n], GtQ[Multiply[a, b], 0]]`; `Or[IntegerQ[n], Not[IntegerQ[m]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], Not[IntegerQ[n]], Or[Or[ILtQ[m, 0], And[EqQ[m, 1], EqQ[n, Multiply[-1, Power[2, -1]]]]], IntegersQ[Add[m, Multiply[-1, 1, Power[2, -1]]], Add[n, Multiply[-1, 1, Power[2, -1]]]]]}
result:     Star[Multiply[Power[Cos[Add[e, Multiply[f, x]]], n], Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], n], Power[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], n], -1]], Int[Multiply[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[m, n]], Power[Power[Cos[Add[e, Multiply[f, x]]], n], -1]], x]]
```

### 4.1.0.2 #16 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingWithCompatiblePowerDomains_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[Multiply[a, b], 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula is proved on the displayed parameter domain.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.5).

```
pattern:    Int[Multiply[Power[Multiply[a., cot[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m, n}, x], Not[IntegerQ[m]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[Multiply[a, Cot[Add[e, Multiply[f, x]]]], m], Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], m]], Int[Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], Add[n, Multiply[-1, m]]], x]]
```
