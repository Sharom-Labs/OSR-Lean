# Chapter07.Section07_01_03.ProofsRules009To012OfPowerOfLinearInArcsinhBySubstitution: 7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_01_03/ProofsRules009To012OfPowerOfLinearInArcsinhBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 7.1.3 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution`. Current proof: `OSR.Rubi.rubi07_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.76).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asinh[Multiply[c, x]]]]]]
```

### 7.1.3 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sech[x]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.3 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sech[x]], x], x, Asinh[Multiply[c, x]]]]
```

### 7.1.3 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution`. Current proof: `OSR.Rubi.rubi07_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex`.
- Review: `EqQ[e, Multiply[Power[c, 2], d]]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #99, `OSR.Rubi.rubi01_01_02_09Rule099OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsSubstitutions` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asinh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[e, Multiply[Power[c, 2], d]], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asinh[Multiply[c, x]]]]]]
```
