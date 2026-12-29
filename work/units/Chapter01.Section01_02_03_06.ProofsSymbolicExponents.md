# Chapter01.Section01_02_03_06.ProofsSymbolicExponents: 1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_06/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.3.6 #10 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.79).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Px_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Px, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[g, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[g, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[g, -1]], Multiply[-1, 1]]], ReplaceAll[Px, Rule[x, Power[x, Multiply[1, Power[g, -1]]]]], Power[Add[a, Multiply[b, Power[x, Multiply[n, Power[g, -1]]]], Multiply[c, Power[x, Multiply[2, n, Power[g, -1]]]]], p]], x], x, Power[x, g]]], NeQ[g, 1]]]
```

### 1.2.3.6 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule010XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `IntegerQ[n]`; `IntegerQ[m]`; `Or[NeQ[Add[m, 1], 0], NeQ[n, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: If m or n is not an integer, the result has no value. Outside the condition n2 = 2 n the formula holds in special cases, such as p = 0.
- Closest exact range: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.79).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Px_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Px, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0], IntegerQ[m]}
result:     With[{Set[g, GCD[Add[m, 1], n]]}, Condition[Star[Multiply[1, Power[g, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[g, -1]], Multiply[-1, 1]]], ReplaceAll[Px, Rule[x, Power[x, Multiply[1, Power[g, -1]]]]], Power[Add[a, Multiply[b, Power[x, Multiply[n, Power[g, -1]]]], Multiply[c, Power[x, Multiply[2, n, Power[g, -1]]]]], p]], x], x, Power[x, g]]], NeQ[g, 1]]]
```

### 1.2.3.6 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule026LinearPowerTimesPolynomialInLinearPowerTimesPowerOfTrinomialInLinearSubstitution_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[u0, v1], Multiply[-1, Multiply[u1, v0]]], 0]`; `NeQ[v1, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.1 #19, `OSR.Rubi.rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRules017To022WithPowersOfQuadraticBinomial` (similarity 0.71).

```
pattern:    Int[Multiply[Power[u_, m.], Px_, Power[Add[a_, Multiply[b., Power[v_, n_]], Multiply[c., Power[v_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, p}, x], EqQ[n2, Multiply[2, n]], LinearPairQ[u, v, x], PolyQ[Px, Power[v, n]]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], SubstFor[v, Px, x], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x, v]]
```
