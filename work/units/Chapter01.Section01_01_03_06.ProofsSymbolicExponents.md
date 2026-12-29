# Chapter01.Section01_01_03_06.ProofsSymbolicExponents: 1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r

File: `OSR/Rubi/Chapter01/Section01_01_03_06/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.1.3.6 #23 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p.], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, m, p, q, r}, x], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[Multiply[g, x], m], Power[Power[x, -1], m]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]]], p], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], q], Power[Add[e, Multiply[f, Power[x, Multiply[-1, n]]]], r], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 1.1.3.6 #1 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[g, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m.], Power[Multiply[b., Power[x_, n_]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, g, m, n, p, q, r}, x], Or[IntegerQ[m], GtQ[g, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[g, m], Power[Multiply[n, Power[b, Add[Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[b, x], Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]], Power[Add[c, Multiply[d, x]], q], Power[Add[e, Multiply[f, x]], r]], x], x, Power[x, n]]]
```

### 1.1.3.6 #1 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[g, 0]]`; `IntegerQ[Multiply[Add[m, 1], Power[n, -1]]]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.6 #9, `OSR.Rubi.rubi01_01_03_06Rule009XPowerTimesThreeBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsSymbolicExponents` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m.], Power[Multiply[b., Power[x_, n_]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.], Power[Add[e_, Multiply[f., Power[x_, n_]]], r.]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, g, m, n, p, q, r}, x], Or[IntegerQ[m], GtQ[g, 0]], IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]}
result:     Star[Multiply[Power[g, m], Power[Multiply[n, Power[b, Add[Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[Multiply[b, x], Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]], Multiply[-1, 1]]], Power[Add[c, Multiply[d, x]], q], Power[Add[e, Multiply[f, x]], r]], x], x, Power[x, n]]]
```
