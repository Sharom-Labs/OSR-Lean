# Chapter01.Section01_02_03_02.ProofsSymbolicExponents: 1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_02/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.2 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule010XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule010XPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.89).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, Multiply[n, Power[k, -1]]]], Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

### 1.2.3.2 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule010XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule010XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.89).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, Multiply[n, Power[k, -1]]]], Multiply[c, Power[x, Multiply[2, n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```

### 1.2.3.2 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule029XPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule029XPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.76).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[n, 0], Not[RationalQ[m]]}
result:     Star[Multiply[-1, Power[d, IntPart[m]], Power[Multiply[d, x], FracPart[m]], Power[Power[x, -1], FracPart[m]]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]], Multiply[c, Power[x, Multiply[-2, n]]]], p], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 1.2.3.2 #40 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule040LinearPowerTimesPowerOfTrinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule040LinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.72).

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[a., Multiply[b., Power[v_, n_]], Multiply[c., Power[v_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, p}, x], EqQ[n2, Multiply[2, n]], LinearPairQ[u, v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x, v]]
```
