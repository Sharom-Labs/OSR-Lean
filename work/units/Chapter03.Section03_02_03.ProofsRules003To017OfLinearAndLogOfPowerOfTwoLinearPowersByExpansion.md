# Chapter03.Section03_02_03.ProofsRules003To017OfLinearAndLogOfPowerOfTwoLinearPowersByExpansion: 3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s

File: `OSR/Rubi/Chapter03/Section03_02_03/ProofsRules003To017OfLinearAndLogOfPowerOfTwoLinearPowersByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

5 open tasks, easiest first.
### 3.2.3 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_03Rule003LogOfPowerOfTwoLinearPowersOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[p, 0]`; `NeQ[q, 0]`; `NeQ[r, 0]`; `NeQ[h, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.8).

```
pattern:    Int[Multiply[Log[Multiply[e., Power[Multiply[f., Power[Add[a., Multiply[b., x_]], p.], Power[Add[c., Multiply[d., x_]], q.]], r.]]], Power[Add[g., Multiply[h., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, p, q, r}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     Add[Multiply[Log[Add[g, Multiply[h, x]]], Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]], Power[h, -1]], Multiply[-1, Star[Multiply[b, p, r, Power[h, -1]], Int[Multiply[Log[Add[g, Multiply[h, x]]], Power[Add[a, Multiply[b, x]], -1]], x]]], Multiply[-1, Star[Multiply[d, q, r, Power[h, -1]], Int[Multiply[Log[Add[g, Multiply[h, x]]], Power[Add[c, Multiply[d, x]], -1]], x]]]]
```

### 3.2.3 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReduction`. Current proof: `OSR.Rubi.rubi03_02_03Rule007SquareOfLogOfPowerOfTwoLinearPowersOverLinearReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[p, 0]`; `NeQ[q, 0]`; `NeQ[r, 0]`; `NeQ[h, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #19, `OSR.Rubi.rubi01_02_02_07Rule019QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsWithPrincipalValues` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Log[Multiply[e., Power[Multiply[f., Power[Add[a., Multiply[b., x_]], p.], Power[Add[c., Multiply[d., x_]], q.]], r.]]], 2], Power[Add[g., Multiply[h., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, p, q, r}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     Add[Multiply[Log[Add[g, Multiply[h, x]]], Power[Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]], 2], Power[h, -1]], Multiply[-1, Star[Multiply[2, b, p, r, Power[h, -1]], Int[Multiply[Log[Add[g, Multiply[h, x]]], Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]], Power[Add[a, Multiply[b, x]], -1]], x]]], Multiply[-1, Star[Multiply[2, d, q, r, Power[h, -1]], Int[Multiply[Log[Add[g, Multiply[h, x]]], Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]], Power[Add[c, Multiply[d, x]], -1]], x]]]]
```

### 3.2.3 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_03Rule010LinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearExpansion`. Current proof: `OSR.Rubi.rubi03_02_03Rule010LinearInLogOfLinearPowerTimesLogOfPowerOfTwoLinearPowersOverLinearExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[p, 0]`; `NeQ[q, 0]`; `NeQ[r, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.72).

```
pattern:    Int[Multiply[Add[s., Multiply[t., Log[Multiply[i., Power[Add[g., Multiply[h., x_]], n.]]]]], Log[Multiply[e., Power[Multiply[f., Power[Add[a., Multiply[b., x_]], p.], Power[Add[c., Multiply[d., x_]], q.]], r.]]], Power[Add[j., Multiply[k., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, i, j, k, s, t, n, p, q, r}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]}
result:     Add[Star[Add[Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]], Multiply[-1, Log[Power[Add[a, Multiply[b, x]], Multiply[p, r]]]], Multiply[-1, Log[Power[Add[c, Multiply[d, x]], Multiply[q, r]]]]], Int[Multiply[Add[s, Multiply[t, Log[Multiply[i, Power[Add[g, Multiply[h, x]], n]]]]], Power[Add[j, Multiply[k, x]], -1]], x]], Int[Multiply[Log[Power[Add[a, Multiply[b, x]], Multiply[p, r]]], Add[s, Multiply[t, Log[Multiply[i, Power[Add[g, Multiply[h, x]], n]]]]], Power[Add[j, Multiply[k, x]], -1]], x], Int[Multiply[Log[Power[Add[c, Multiply[d, x]], Multiply[q, r]]], Add[s, Multiply[t, Log[Multiply[i, Power[Add[g, Multiply[h, x]], n]]]]], Power[Add[j, Multiply[k, x]], -1]], x]]
```

### 3.2.3 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_03Rule005SquareOfLogOfPowerOfTwoLinearPowersOverLinearExpansion`. Current proof: `OSR.Rubi.rubi03_02_03Rule005SquareOfLogOfPowerOfTwoLinearPowersOverLinearExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[p, 0]`; `NeQ[q, 0]`; `NeQ[r, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #11, `OSR.Rubi.rubi01_02_01_07Version4_16Rule011QuadraticBinomialPowerTimesQuadraticPowerTimesQuadraticReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Log[Multiply[e., Power[Multiply[f., Power[Add[a., Multiply[b., x_]], p.], Power[Add[c., Multiply[d., x_]], q.]], r.]]], 2], Power[Add[g., Multiply[h., x_]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, p, q, r}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, g], Multiply[-1, a, h]], 0]}
result:     Add[Int[Multiply[Power[Add[Log[Power[Add[a, Multiply[b, x]], Multiply[p, r]]], Log[Power[Add[c, Multiply[d, x]], Multiply[q, r]]]], 2], Power[Add[g, Multiply[h, x]], -1]], x], Multiply[Add[Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]], Multiply[-1, Log[Power[Add[a, Multiply[b, x]], Multiply[p, r]]]], Multiply[-1, Log[Power[Add[c, Multiply[d, x]], Multiply[q, r]]]]], Add[Star[2, Int[Multiply[Log[Power[Add[c, Multiply[d, x]], Multiply[q, r]]], Power[Add[g, Multiply[h, x]], -1]], x]], Int[Multiply[Add[Log[Power[Add[a, Multiply[b, x]], Multiply[p, r]]], Multiply[-1, Log[Power[Add[c, Multiply[d, x]], Multiply[q, r]]]], Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]]], Power[Add[g, Multiply[h, x]], -1]], x]]]]
```

### 3.2.3 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansion`. Current proof: `OSR.Rubi.rubi03_02_03Rule017PolynomialTimesLogOfPowerOfTwoLinearPowersOverPolynomialExpansion_holds_complex`.
- Review: `NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0]`; `NeQ[b, 0]`; `NeQ[d, 0]`; `NeQ[p, 0]`; `NeQ[q, 0]`; `NeQ[r, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.5 #44, `OSR.Rubi.rubi01_02_01_05Rule044LinearOverProductOfQuadraticAndSqrtQuadraticBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsSubstitutions` (similarity 0.65).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[RFx., Log[Multiply[e., Power[Multiply[f., Power[Add[a., Multiply[b., x_]], p.], Power[Add[c., Multiply[d., x_]], q.]], r.]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, p, q, r}, x], RationalFunctionQ[RFx, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], Not[MatchQ[RFx, Condition[Multiply[u., Power[Add[a, Multiply[b, x]], m.], Power[Add[c, Multiply[d, x]], n.]], IntegersQ[m, n]]]]}
result:     Add[Star[Multiply[p, r], Int[Multiply[RFx, Log[Add[a, Multiply[b, x]]]], x]], Star[Multiply[q, r], Int[Multiply[RFx, Log[Add[c, Multiply[d, x]]]], x]], Multiply[-1, Star[Add[Multiply[p, r, Log[Add[a, Multiply[b, x]]]], Multiply[q, r, Log[Add[c, Multiply[d, x]]]], Multiply[-1, Log[Multiply[e, Power[Multiply[f, Power[Add[a, Multiply[b, x]], p], Power[Add[c, Multiply[d, x]], q]], r]]]]], Int[RFx, x]]]]
```
