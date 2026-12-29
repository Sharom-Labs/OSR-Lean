# Chapter01.Section01_01_03_02.ProofsSymbolicExponents: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.1.3.2 #78 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, c, m, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], ILtQ[Multiply[2, n], 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[c, -1], Power[Multiply[c, x], Add[m, 1]], Power[Multiply[1, Power[x, -1]], Add[m, 1]]], Subst[Int[Multiply[Power[Add[a1, Multiply[b1, Power[x, Multiply[-1, n]]]], p], Power[Add[a2, Multiply[b2, Power[x, Multiply[-1, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 1.1.3.2 #77 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule077XPowerTimesBinomialPowerSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, p}, x], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[c, -1], Power[Multiply[c, x], Add[m, 1]], Power[Multiply[1, Power[x, -1]], Add[m, 1]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 1.1.3.2 #112 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_01_03_02Rule112LinearPowerTimesPowerOfBinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #17, `OSR.Rubi.rubi01_01_03_02Rule017XPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsSymbolicExponents` (similarity 0.6).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[a_, Multiply[b., Power[v_, n_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, m, n, p}, x], LinearPairQ[u, v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], p]], x], x, v]]
```
