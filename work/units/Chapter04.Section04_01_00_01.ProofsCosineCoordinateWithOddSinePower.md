# Chapter04.Section04_01_00_01.ProofsCosineCoordinateWithOddSinePower: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsCosineCoordinateWithOddSinePower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.1.0.1 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_complex`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `NeQ[a, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 1.1.1.3 #37, `OSR.Rubi.rubi01_01_01_03Rule037OneOverProductOfLinearAndSqrtLinearAndLinearToThreeFourthsSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRootSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[a., cos[Add[e., Multiply[f., x_]]]], m.], Power[sin[Add[e., Multiply[f., x_]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, e, f, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[And[And[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], GtQ[m, 0]], LeQ[m, n]]]}
result:     Star[Multiply[-1, Power[Multiply[a, f], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], x], x, Multiply[a, Cos[Add[e, Multiply[f, x]]]]]]
```

### 4.1.0.1 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests`. Current proof: `OSR.Rubi.rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitutionWithoutSelectionTests_holds_real`.
- Review: `IntegerQ[Multiply[Add[n, -1], Power[2, -1]]]`; `NeQ[a, 0]`; `NeQ[f, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The substitution or rewrite is justified under the displayed conditions.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.68).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Multiply[a., cos[Add[e., Multiply[f., x_]]]], m.], Power[sin[Add[e., Multiply[f., x_]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, e, f, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[And[And[IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], GtQ[m, 0]], LeQ[m, n]]]}
result:     Star[Multiply[-1, Power[Multiply[a, f], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], x], x, Multiply[a, Cos[Add[e, Multiply[f, x]]]]]]
```
