# Chapter01.Section01_02_01_02.ProofsFactoredQuadratic: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsFactoredQuadratic.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.1.2 #136 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_02UnreleasedRule136LinearPowerTimesQuadraticPowerSubstitution_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `Or[IntegerQ[p], GtQ[0, c]]`; `Or[IntegerQ[p], GtQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]]`; `Defined[Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For the other parameters see the variants with absolute values and off the branch cuts.
- Closest exact range: 1.2.1.2 #91, `OSR.Rubi.rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsHalfRoot` (similarity 0.74).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], Not[IntegerQ[p]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Power[Add[1, Multiply[-1, Add[d, Multiply[e, x]], Power[Add[d, Multiply[-1, e, Add[b, Multiply[-1, q]], Power[Multiply[2, c], -1]]], -1]]], p], Power[Add[1, Multiply[-1, Add[d, Multiply[e, x]], Power[Add[d, Multiply[-1, e, Add[b, q], Power[Multiply[2, c], -1]]], -1]]], p]], -1], Subst[Int[Multiply[Power[x, m], Power[Simp[Add[1, Multiply[-1, x, Power[Add[d, Multiply[-1, e, Add[b, Multiply[-1, q]], Power[Multiply[2, c], -1]]], -1]]], x], p], Power[Simp[Add[1, Multiply[-1, x, Power[Add[d, Multiply[-1, e, Add[b, q], Power[Multiply[2, c], -1]]], -1]]], x], p]], x], x, Add[d, Multiply[e, x]]]]]
```

### 1.2.1.2 #87 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_02Rule087LinearPowerTimesQuadraticPowerSubstitution_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `Or[IntegerQ[p], GtQ[0, c]]`; `Or[IntegerQ[p], GtQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]]`; `Defined[Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For the other parameters see the variants with absolute values and off the branch cuts.
- Closest exact range: 1.2.1.2 #80, `OSR.Rubi.rubi01_02_01_02Rule080LinearPowerOverSqrtQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsHalfRoot` (similarity 0.72).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Power[Add[1, Multiply[-1, Add[d, Multiply[e, x]], Power[Add[d, Multiply[-1, e, Add[b, Multiply[-1, q]], Power[Multiply[2, c], -1]]], -1]]], p], Power[Add[1, Multiply[-1, Add[d, Multiply[e, x]], Power[Add[d, Multiply[-1, e, Add[b, q], Power[Multiply[2, c], -1]]], -1]]], p]], -1]], Subst[Int[Multiply[Power[x, m], Power[Simp[Add[1, Multiply[-1, x, Power[Add[d, Multiply[-1, e, Add[b, Multiply[-1, q]], Power[Multiply[2, c], -1]]], -1]]], x], p], Power[Simp[Add[1, Multiply[-1, x, Power[Add[d, Multiply[-1, e, Add[b, q], Power[Multiply[2, c], -1]]], -1]]], x], p]], x], x, Add[d, Multiply[e, x]]]]]
```

### 1.2.1.2 #137 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_02UnreleasedRule137LinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `Or[IntegerQ[p], GtQ[0, c]]`; `Or[IntegerQ[p], GtQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]]`; `Defined[Rt[Multiply[Multiply[-1, a], c], 2]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For the other parameters see the variants with absolute values and off the branch cuts.
- Closest exact range: 1.2.1.2 #92, `OSR.Rubi.rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsHalfRoot` (similarity 0.67).
  Reason: Over ℂ see the variant off the branch cuts.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, p}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Multiply[Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Multiply[e, Power[Add[1, Multiply[-1, Add[d, Multiply[e, x]], Power[Add[d, Multiply[e, q, Power[c, -1]]], -1]]], p], Power[Add[1, Multiply[-1, Add[d, Multiply[e, x]], Power[Add[d, Multiply[-1, e, q, Power[c, -1]]], -1]]], p]], -1], Subst[Int[Multiply[Power[x, m], Power[Simp[Add[1, Multiply[-1, x, Power[Add[d, Multiply[e, q, Power[c, -1]]], -1]]], x], p], Power[Simp[Add[1, Multiply[-1, x, Power[Add[d, Multiply[-1, e, q, Power[c, -1]]], -1]]], x], p]], x], x, Add[d, Multiply[e, x]]]]]
```
