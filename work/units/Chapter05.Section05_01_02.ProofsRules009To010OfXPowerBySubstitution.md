# Chapter05.Section05_01_02.ProofsRules009To010OfXPowerBySubstitution: 5.1.2 (d x)^m (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_02/ProofsRules009To010OfXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.1.2 #10 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution`. Current proof: `OSR.Rubi.rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_real`.
- Review: `IntegerQ[m]`; `NeQ[n, -1]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.2 #4, `OSR.Rubi.rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_condition_range_exact_real` in `OSR.Rubi.Chapter05.Section05_01_02.ProofsRule004PowerOfLinearInArccosOverXSubstitution` (similarity 0.3).
  Reason: Over ℝ, at c = 0 the written substitution is arccos(0) = π/2, where its residual tangent is undefined. The proof covers every c ≠ 0 wherever the source has a value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[-1, Power[x, m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Acos[Multiply[c, x]]]]]]]]
```

### 5.1.2 #9 (release), real — make the condition exact (hard)

- Rule: `integration.rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution`. Current proof: `OSR.Rubi.rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_real`.
- Review: `IntegerQ[m]`; `NeQ[n, -1]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.2 #3, `OSR.Rubi.rubi05_01_02Rule003PowerOfLinearInArcsinOverXSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_01_02.ProofsRule003PowerOfLinearInArcsinOverXSubstitution` (similarity 0.29).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[Power[x, m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Asin[Multiply[c, x]]]]]]]]
```

### 5.1.2 #9 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution`. Current proof: `OSR.Rubi.rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex`.
- Review: `IntegerQ[m]`; `NeQ[n, -1]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.2 #3, `OSR.Rubi.rubi05_01_02Rule003PowerOfLinearInArcsinOverXSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_02.ProofsRule003PowerOfLinearInArcsinOverXSubstitution` (similarity 0.29).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[Power[x, m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[a, Multiply[b, Asin[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Asin[Multiply[c, x]]]]]]]]
```

### 5.1.2 #10 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution`. Current proof: `OSR.Rubi.rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution_holds_complex`.
- Review: `IntegerQ[m]`; `NeQ[n, -1]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.2 #3, `OSR.Rubi.rubi05_01_02Rule003PowerOfLinearInArcsinOverXSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_02.ProofsRule003PowerOfLinearInArcsinOverXSubstitution` (similarity 0.25).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[-1, Power[x, m], Sqrt[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]]], Power[Add[a, Multiply[b, Acos[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Acos[Multiply[c, x]]]]]]]]
```
