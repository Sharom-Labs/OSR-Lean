# Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRule116AndVersion4_16Rules012To019OfXPowerAndTrinomialPowerByRewriting: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsLocallyConstantFactorRule116AndVersion4_16Rules012To019OfXPowerAndTrinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.4 #19 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Version4_16Rule019XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #65, `OSR.Rubi.rubi01_02_02_04Version4_16Rule065XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[x, n], Power[e, -1]]], FracPart[p]]], -1], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], Add[q, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], Power[x, n]]], p]], x]]
```

### 1.2.3.4 #12 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.7).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, n]]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Power[Multiply[f, x], m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, n]]], Multiply[2, p]]], x]]
```

### 1.2.3.4 #116 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[non2, Multiply[n, Power[2, -1]]]`; `EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]`; `NeQ[Multiply[e1, e2], 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d1_, Multiply[e1., Power[x_, non2.]]], q.], Power[Add[d2_, Multiply[e2., Power[x_, non2.]]], q.], Power[Add[a., Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[non2, Multiply[n, Power[2, -1]]], EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]}
result:     Star[Multiply[Power[Add[d1, Multiply[e1, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Add[d2, Multiply[e2, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #116 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[non2, Multiply[n, Power[2, -1]]]`; `EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]`; `NeQ[Multiply[e1, e2], 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #51, `OSR.Rubi.rubi01_01_03_04Rule051XOverProductOfCubeRootOfCubicBinomialAndCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWithPrincipalValuesByRotation` (similarity 0.71).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Add[d1_, Multiply[e1., Power[x_, non2.]]], q.], Power[Add[d2_, Multiply[e2., Power[x_, non2.]]], q.], Power[Add[a., Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[non2, Multiply[n, Power[2, -1]]], EqQ[Add[Multiply[d2, e1], Multiply[d1, e2]], 0]}
result:     Star[Multiply[Power[Add[d1, Multiply[e1, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Add[d2, Multiply[e2, Power[x, Multiply[n, Power[2, -1]]]]], FracPart[q]], Power[Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[Multiply[f, x], m], Power[Add[Multiply[d1, d2], Multiply[e1, e2, Power[x, n]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```
