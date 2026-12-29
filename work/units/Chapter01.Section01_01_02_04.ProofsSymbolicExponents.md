# Chapter01.Section01_01_02_04.ProofsSymbolicExponents: 1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_04/ProofsSymbolicExponents.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.1.2.4 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.1.2.4 #65, `OSR.Rubi.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsSymbolicExponents` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], p]], x], x, Power[x, 2]]]
```

### 1.1.2.4 #65 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule065XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.], Power[Add[c_, Multiply[d., Power[x_, 2]]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p, q}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[Simplify[Add[m, Multiply[2, p]]]], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[e, x], m], Power[Multiply[2, x, Power[Power[x, 2], Add[Simplify[Multiply[Add[m, 1], Power[2, -1]]], Multiply[-1, 1]]]], -1]], Subst[Int[Multiply[Power[x, Add[Simplify[Multiply[Add[m, 1], Power[2, -1]]], Multiply[-1, 1]]], Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], x], x, Power[x, 2]]]
```

### 1.1.2.4 #4 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution`. Current proof: `OSR.Rubi.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex`.
- Review: `IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the formula holds for every m that is no even integer (the variant _real_exponent); over ℂ, x^m and the power of x^2 can differ by a constant factor for other m.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.52).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p_], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, p}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]]}
result:     Star[Multiply[1, Power[2, -1]], Subst[Int[Multiply[Power[x, Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], p]], x], x, Power[x, 2]]]
```
