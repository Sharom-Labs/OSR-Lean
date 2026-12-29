# Chapter04.Section04_01_01_02.ProofsSineCoordinateWithOddCosinePower: 4.1.1.2 (g cos)^p (a+b sin)^m

File: `OSR/Rubi/Chapter04/Section04_01_01_02/ProofsSineCoordinateWithOddCosinePower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.1.2 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule001CosPowerTimesPowerOfLinearInSinSubstitutionWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule001CosPowerTimesPowerOfLinearInSinSubstitutionWithoutSelectionTests_holds_real`.
- Review: `IntegerQ[Multiply[Add[p, -1], Power[2, -1]]]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.61).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], p.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m}, x], IntegerQ[Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[GeQ[p, -1], Not[IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]]]}
result:     Star[Multiply[1, Power[Multiply[Power[b, p], f], -1]], Subst[Int[Multiply[Power[Add[a, x], Add[m, Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[-1, x]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], x], x, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]]
```

### 4.1.1.2 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_01_02Rule001CosPowerTimesPowerOfLinearInSinSubstitutionWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_01_02Rule001CosPowerTimesPowerOfLinearInSinSubstitutionWithoutSelectionTests_holds_complex`.
- Review: `IntegerQ[Multiply[Add[p, -1], Power[2, -1]]]`; `EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]`; `NeQ[f, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 4.1.1.2 #6, `OSR.Rubi.rubi04_01_01_02Rule006CosPowerTimesPowerOfLinearInSinReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules004To006OfCosPowerAndPowerOfLinearInSin` (similarity 0.61).

```
pattern:    Int[Multiply[Power[cos[Add[e., Multiply[f., x_]]], p.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m.]], x_symbol]
Rubi tests: {FreeQ[{a, b, e, f, m}, x], IntegerQ[Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Or[GeQ[p, -1], Not[IntegerQ[Add[m, Multiply[1, Power[2, -1]]]]]]}
result:     Star[Multiply[1, Power[Multiply[Power[b, p], f], -1]], Subst[Int[Multiply[Power[Add[a, x], Add[m, Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], Power[Add[a, Multiply[-1, x]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], x], x, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]]
```
