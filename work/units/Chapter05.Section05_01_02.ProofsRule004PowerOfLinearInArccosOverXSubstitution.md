# Chapter05.Section05_01_02.ProofsRule004PowerOfLinearInArccosOverXSubstitution: 5.1.2 (d x)^m (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_02/ProofsRule004PowerOfLinearInArccosOverXSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 5.1.2 #4 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution`. Current proof: `OSR.Rubi.rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ, at c = 0 the written substitution is arccos(0) = π/2, where its residual tangent is undefined. The proof covers every c ≠ 0 wherever the source has a value.
- Closest exact range: 5.1.2 #3, `OSR.Rubi.rubi05_01_02Rule003PowerOfLinearInArcsinOverXSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_02.ProofsRule003PowerOfLinearInArcsinOverXSubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[n, 0]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Tan[x]], x], x, Acos[Multiply[c, x]]]]
```
