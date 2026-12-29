# Chapter07.Section07_02_05.ProofsRules001To020OfPowerOfLinearInArccoshAndLinearPowerBySubstitution: 7.2.5 u (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_05/ProofsRules001To020OfPowerOfLinearInArccoshAndLinearPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 7.2.5 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #4, `OSR.Rubi.rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sinh[x], Power[Add[Multiply[c, d], Multiply[e, Cosh[x]]], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.5 #1 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[n, 0]}
result:     Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sinh[x], Power[Add[Multiply[c, d], Multiply[e, Cosh[x]]], -1]], x], x, Acosh[Multiply[c, x]]]
```

### 7.2.5 #1 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule001PowerOfLinearInArccoshOverLinearSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d., Multiply[e., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], IGtQ[n, 0]}
result:     Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sinh[x], Power[Add[Multiply[c, d], Multiply[e, Cosh[x]]], -1]], x], x, Acosh[Multiply[c, x]]]
```

### 7.2.5 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.5 #1, `OSR.Rubi.rubi07_01_05Rule001PowerOfLinearInArcsinhOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_05.ProofsRules001To018OfPowerOfLinearInArcsinhAndLinearPowerBySubstitution` (similarity 0.74).

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], IGtQ[m, 0]}
result:     Star[Multiply[1, Power[Power[c, Add[m, 1]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sinh[x], Power[Add[Multiply[c, d], Multiply[e, Cosh[x]]], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.5 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_real`.
- Review: `EqQ[Add[e1, Multiply[-1, c, d1]], 0]`; `EqQ[Add[e2, Multiply[c, d2]], 0]`; `GtQ[d1, 0]`; `LtQ[d2, 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #109, `OSR.Rubi.rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g, n}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[m], GtQ[d1, 0], LtQ[d2, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[Multiply[-1, d1, d2]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Cosh[x]]], m]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.5 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[e1, Multiply[-1, c, d1]], 0]`; `EqQ[Add[e2, Multiply[c, d2]], 0]`; `GtQ[d1, 0]`; `LtQ[d2, 0]`; `Or[IntegerQ[m], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #109, `OSR.Rubi.rubi02_03Rule109PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g, n}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IntegerQ[m], GtQ[d1, 0], LtQ[d2, 0], Or[GtQ[m, 0], IGtQ[n, 0]]}
result:     Star[Multiply[1, Power[Multiply[Power[c, Add[m, 1]], Sqrt[Multiply[-1, d1, d2]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Power[Add[Multiply[c, f], Multiply[g, Cosh[x]]], m]], x], x, Acosh[Multiply[c, x]]]]
```
