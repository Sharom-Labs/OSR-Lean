# Chapter01.Section01_01_03_04.ProofsSymbolicExponents: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.3.4 #59 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule059XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[Multiply[e, x], m], Power[Power[x, -1], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]]], p], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], q], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 1.1.3.4 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Rule001TwoXPowersTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule001TwoXPowersTimesBinomialPowerSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #71, `OSR.Rubi.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.66).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Multiply[b., Power[x_, n_]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, m, n, p, q}, x], Or[IntegerQ[m], GtQ[e, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[e, m], Power[Multiply[n, Power[b, Add[Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[b, x], Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]], Power[Add[c, Multiply[d, x]], q]], x], x, Power[x, n]]]
```

### 1.1.3.4 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Rule001TwoXPowersTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule001TwoXPowersTimesBinomialPowerSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #71, `OSR.Rubi.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.66).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Multiply[b., Power[x_, n_]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, m, n, p, q}, x], Or[IntegerQ[m], GtQ[e, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[e, m], Power[Multiply[n, Power[b, Add[Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[b, x], Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]], Power[Add[c, Multiply[d, x]], q]], x], x, Power[x, n]]]
```

### 1.1.3.4 #76 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_04Rule076LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_04Rule076LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.59).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[a., Multiply[b., Power[v_, n_]]], p.], Power[Add[c., Multiply[d., Power[v_, n_]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p, q}, x], LinearPairQ[u, v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[c, Multiply[d, Power[x, n]]], q]], x], x, v]]
```
