# Chapter04.Section04_01_00_02.ProofsMixedTrigPowersWithIntegralTangentOrder: 4.1.0.2 (a trg)^m (b tan)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_02/ProofsMixedTrigPowersWithIntegralTangentOrder.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 4.1.0.2 #18 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `NeQ[a, 0]`; `NeQ[f, 0]`; `EqQ[b, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Multiply[a., sec[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, e, f, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[And[IntegerQ[Multiply[m, Power[2, -1]]], LtQ[0, m, Add[n, 1]]]]}
result:     Star[Multiply[a, Power[f, -1]], Subst[Int[Multiply[Power[Multiply[a, x], Add[m, Multiply[-1, 1]]], Power[Add[-1, Power[x, 2]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], x], x, Sec[Add[e, Multiply[f, x]]]]]
```

### 4.1.0.2 #18 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitutionWithoutSelectionTests_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `NeQ[a, 0]`; `NeQ[f, 0]`; `EqQ[b, 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Multiply[a., sec[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, e, f, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[And[IntegerQ[Multiply[m, Power[2, -1]]], LtQ[0, m, Add[n, 1]]]]}
result:     Star[Multiply[a, Power[f, -1]], Subst[Int[Multiply[Power[Multiply[a, x], Add[m, Multiply[-1, 1]]], Power[Add[-1, Power[x, 2]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], x], x, Sec[Add[e, Multiply[f, x]]]]]
```

### 4.1.0.2 #12 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_real`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.45).

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m_], Power[tan[Add[e., Multiply[f., x_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, e, f, m}, x], IntegerQ[n], Not[IntegerQ[m]]}
result:     Star[Multiply[1, Power[Power[a, n], -1]], Int[Multiply[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[m, n]], Power[Power[Cos[Add[e, Multiply[f, x]]], n], -1]], x]]
```

### 4.1.0.2 #12 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_00_02Rule012SinPowerTimesTanPowerRewritingWithoutSelectionTests_holds_complex`.
- Review: `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 4.1.0.2 #6, `OSR.Rubi.rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRules006To008WithPowersOfSinAndTanByReduction` (similarity 0.45).

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m_], Power[tan[Add[e., Multiply[f., x_]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, e, f, m}, x], IntegerQ[n], Not[IntegerQ[m]]}
result:     Star[Multiply[1, Power[Power[a, n], -1]], Int[Multiply[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[m, n]], Power[Power[Cos[Add[e, Multiply[f, x]]], n], -1]], x]]
```
