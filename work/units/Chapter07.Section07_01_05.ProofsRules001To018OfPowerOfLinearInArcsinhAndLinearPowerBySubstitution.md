# Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution: 7.1.5 u (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_05/ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 7.1.5 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution`. Current proof: `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.85).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Cosh[x], Power[Add[Multiply[c, d], Multiply[e, Sinh[x]]], m]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.5 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IntegerQ[m], GtQ[d, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Sinh[x]]], m]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.5 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_05Rule018LinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `GtQ[d, 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.57).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IntegerQ[m], GtQ[d, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[d]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Sinh[x]]], m]], x], x, Asinh[Multiply[c, x]]]]
```
