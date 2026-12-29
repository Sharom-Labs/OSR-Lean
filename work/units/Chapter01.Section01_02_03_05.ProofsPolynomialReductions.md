# Chapter01.Section01_02_03_05.ProofsPolynomialReductions: 1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_05/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.5 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `LeQ[Expon[P3, x], 3]`; `EqQ[n2, Multiply[2, n]]`; `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #10, `OSR.Rubi.rubi01_02_01_07Version4_16Rule010TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules001To010OfTwoQuadraticPowers` (similarity 0.79).

```
pattern:    Int[Multiply[P3_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[n2, Multiply[2, n]], PolyQ[P3, Power[x, n], 3], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[p, -1]}
result:     With[{Set[d, Coeff[P3, Power[x, n], 0]], Set[e, Coeff[P3, Power[x, n], 1]], Set[f, Coeff[P3, Power[x, n], 2]], Set[g, Coeff[P3, Power[x, n], 3]]}, Add[Multiply[-1, x, Add[Multiply[Power[b, 2], c, d], Multiply[-1, 2, a, c, Add[Multiply[c, d], Multiply[-1, a, f]]], Multiply[-1, a, b, Add[Multiply[c, e], Multiply[a, g]]], Multiply[Add[Multiply[b, c, Add[Multiply[c, d], Multiply[a, f]]], Multiply[-1, a, Power[b, 2], g], Multiply[-1, 2, a, c, Add[Multiply[c, e], Multiply[-1, a, g]]]], Power[x, n]]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[a, c, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, c, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Simp[Add[Multiply[a, b, Add[Multiply[c, e], Multiply[a, g]]], Multiply[-1, Power[b, 2], c, d, Add[n, Multiply[n, p], 1]], Multiply[-1, 2, a, c, Add[Multiply[a, f], Multiply[-1, c, d, Add[Multiply[2, n, Add[p, 1]], 1]]]], Multiply[Add[Multiply[a, Power[b, 2], g, Add[Multiply[n, Add[p, 2]], 1]], Multiply[-1, b, c, Add[Multiply[c, d], Multiply[a, f]], Add[Multiply[n, Add[Multiply[2, p], 3]], 1]], Multiply[-1, 2, a, c, Add[Multiply[a, g, Add[n, 1]], Multiply[-1, c, e, Add[Multiply[n, Add[Multiply[2, p], 3]], 1]]]]], Power[x, n]]], x]], x]]]]]
```

### 1.2.3.5 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule020PolynomialInXPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `LeQ[Expon[P3, x], 3]`; `EqQ[n2, Multiply[2, n]]`; `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #10, `OSR.Rubi.rubi01_02_01_07Version4_16Rule010TwoQuadraticPowersTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules001To010OfTwoQuadraticPowers` (similarity 0.79).

```
pattern:    Int[Multiply[P3_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[n2, Multiply[2, n]], PolyQ[P3, Power[x, n], 3], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[p, -1]}
result:     With[{Set[d, Coeff[P3, Power[x, n], 0]], Set[e, Coeff[P3, Power[x, n], 1]], Set[f, Coeff[P3, Power[x, n], 2]], Set[g, Coeff[P3, Power[x, n], 3]]}, Add[Multiply[-1, x, Add[Multiply[Power[b, 2], c, d], Multiply[-1, 2, a, c, Add[Multiply[c, d], Multiply[-1, a, f]]], Multiply[-1, a, b, Add[Multiply[c, e], Multiply[a, g]]], Multiply[Add[Multiply[b, c, Add[Multiply[c, d], Multiply[a, f]]], Multiply[-1, a, Power[b, 2], g], Multiply[-1, 2, a, c, Add[Multiply[c, e], Multiply[-1, a, g]]]], Power[x, n]]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[a, c, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, c, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Simp[Add[Multiply[a, b, Add[Multiply[c, e], Multiply[a, g]]], Multiply[-1, Power[b, 2], c, d, Add[n, Multiply[n, p], 1]], Multiply[-1, 2, a, c, Add[Multiply[a, f], Multiply[-1, c, d, Add[Multiply[2, n, Add[p, 1]], 1]]]], Multiply[Add[Multiply[a, Power[b, 2], g, Add[Multiply[n, Add[p, 2]], 1]], Multiply[-1, b, c, Add[Multiply[c, d], Multiply[a, f]], Add[Multiply[n, Add[Multiply[2, p], 3]], 1]], Multiply[-1, 2, a, c, Add[Multiply[a, g, Add[n, 1]], Multiply[-1, c, e, Add[Multiply[n, Add[Multiply[2, p], 3]], 1]]]]], Power[x, n]]], x]], x]]]]]
```

### 1.2.3.5 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `EqQ[n2, Multiply[2, n]]`; `NeQ[a, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.77).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[n2, Multiply[2, n]], PolyQ[P2, Power[x, n], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[p, -1]}
result:     With[{Set[d, Coeff[P2, Power[x, n], 0]], Set[e, Coeff[P2, Power[x, n], 1]], Set[f, Coeff[P2, Power[x, n], 2]]}, Add[Multiply[-1, x, Add[Multiply[Power[b, 2], d], Multiply[-1, 2, a, Add[Multiply[c, d], Multiply[-1, a, f]]], Multiply[-1, a, b, e], Multiply[Add[Multiply[b, Add[Multiply[c, d], Multiply[a, f]]], Multiply[-1, 2, a, c, e]], Power[x, n]]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Simp[Add[Multiply[a, b, e], Multiply[-1, Power[b, 2], d, Add[n, Multiply[n, p], 1]], Multiply[-1, 2, a, Add[Multiply[a, f], Multiply[-1, c, d, Add[Multiply[2, n, Add[p, 1]], 1]]]], Multiply[-1, Add[Multiply[b, Add[Multiply[c, d], Multiply[a, f]], Add[Multiply[n, Add[Multiply[2, p], 3]], 1]], Multiply[-1, 2, a, c, e, Add[Multiply[n, Add[Multiply[2, p], 3]], 1]]], Power[x, n]]], x]], x]]]]]
```

### 1.2.3.5 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule021PolynomialInXPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `EqQ[n2, Multiply[2, n]]`; `NeQ[a, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`; `NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.77).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n}, x], EqQ[n2, Multiply[2, n]], PolyQ[P2, Power[x, n], 2], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[p, -1]}
result:     With[{Set[d, Coeff[P2, Power[x, n], 0]], Set[e, Coeff[P2, Power[x, n], 1]], Set[f, Coeff[P2, Power[x, n], 2]]}, Add[Multiply[-1, x, Add[Multiply[Power[b, 2], d], Multiply[-1, 2, a, Add[Multiply[c, d], Multiply[-1, a, f]]], Multiply[-1, a, b, e], Multiply[Add[Multiply[b, Add[Multiply[c, d], Multiply[a, f]]], Multiply[-1, 2, a, c, e]], Power[x, n]]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, n, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Simp[Add[Multiply[a, b, e], Multiply[-1, Power[b, 2], d, Add[n, Multiply[n, p], 1]], Multiply[-1, 2, a, Add[Multiply[a, f], Multiply[-1, c, d, Add[Multiply[2, n, Add[p, 1]], 1]]]], Multiply[-1, Add[Multiply[b, Add[Multiply[c, d], Multiply[a, f]], Add[Multiply[n, Add[Multiply[2, p], 3]], 1]], Multiply[-1, 2, a, c, e, Add[Multiply[n, Add[Multiply[2, p], 3]], 1]]], Power[x, n]]], x]], x]]]]]
```
