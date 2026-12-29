# Chapter07.Section07_02_03.ProofsRules016To020OfPowerOfLinearInArccoshBySubstitution: 7.2.3 (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_03/ProofsRules016To020OfPowerOfLinearInArccoshBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 7.2.3 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule019QuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_03Rule019QuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.3 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule019QuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_03Rule019QuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #102, `OSR.Rubi.rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules002To145OfXPowerByExpansion` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Multiply[Power[Add[1, Multiply[c, x]], p], Power[Add[-1, Multiply[c, x]], p]], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.3 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, n}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.3 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitution_holds_complex`.
- Review: `EqQ[e1, Multiply[c, d1]]`; `EqQ[e2, Multiply[-1, c, d2]]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #35, `OSR.Rubi.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[d1_, Multiply[e1., x_]], p.], Power[Add[d2_, Multiply[e2., x_]], p.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, n}, x], EqQ[e1, Multiply[c, d1]], EqQ[e2, Multiply[-1, c, d2]], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d1, Multiply[e1, x]], p], Power[Power[Add[1, Multiply[c, x]], p], -1]]], Simp[Multiply[Power[Add[d2, Multiply[e2, x]], p], Power[Power[Add[-1, Multiply[c, x]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sinh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]
```

### 7.2.3 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule016PowerOfLinearInArccoshOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_03Rule016PowerOfLinearInArccoshOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Csch[x]], x], x, Acosh[Multiply[c, x]]]]
```

### 7.2.3 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_03Rule016PowerOfLinearInArccoshOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_03Rule016PowerOfLinearInArccoshOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #9, `OSR.Rubi.rubi01_02_01_01Version4_16Rule009OneOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsSubstitutions` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Csch[x]], x], x, Acosh[Multiply[c, x]]]]
```
