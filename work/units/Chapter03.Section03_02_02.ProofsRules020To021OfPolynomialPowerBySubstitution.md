# Chapter03.Section03_02_02.ProofsRules020To021OfPolynomialPowerBySubstitution: 3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p

File: `OSR/Rubi/Chapter03/Section03_02_02/ProofsRules020To021OfPolynomialPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 3.2.2 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real`.
- Review: `FreeQ[p, x]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #31, `OSR.Rubi.rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsWithPrincipalValues` (similarity 0.71).

```
pattern:    Int[Multiply[Power[P2x_, m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B, n}, x], PolyQ[P2x, x, 2], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     With[{Set[f, Coeff[P2x, x, 0]], Set[g, Coeff[P2x, x, 1]], Set[h, Coeff[P2x, x, 2]]}, Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[Power[b, 2], f], Multiply[-1, a, b, g], Multiply[Power[a, 2], h], Multiply[-1, Add[Multiply[2, b, d, f], Multiply[-1, b, c, g], Multiply[-1, a, d, g], Multiply[2, a, c, h]], x], Multiply[Add[Multiply[Power[d, 2], f], Multiply[-1, c, d, g], Multiply[Power[c, 2], h]], Power[x, 2]]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Multiply[2, Add[m, 1]]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]]
```

### 3.2.2 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_real`.
- Review: `FreeQ[p, x]`; `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #32, `OSR.Rubi.rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsWithPrincipalValues` (similarity 0.7).

```
pattern:    Int[Multiply[Power[P2x_, m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B, n}, x], PolyQ[P2x, x, 2], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     With[{Set[f, Coeff[P2x, x, 0]], Set[g, Coeff[P2x, x, 1]], Set[h, Coeff[P2x, x, 2]]}, Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[Power[b, 2], f], Multiply[-1, a, b, g], Multiply[Power[a, 2], h], Multiply[-1, Add[Multiply[2, b, d, f], Multiply[-1, b, c, g], Multiply[-1, a, d, g], Multiply[2, a, c, h]], x], Multiply[Add[Multiply[Power[d, 2], f], Multiply[-1, c, d, g], Multiply[Power[c, 2], h]], Power[x, 2]]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Multiply[2, Add[m, 1]]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]]
```

### 3.2.2 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule020PolynomialPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex`.
- Review: `FreeQ[p, x]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.2 #35, `OSR.Rubi.rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules035To038BySubstitution` (similarity 0.69).

```
pattern:    Int[Multiply[Power[P2x_, m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], -1]], n.]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B, n}, x], PolyQ[P2x, x, 2], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     With[{Set[f, Coeff[P2x, x, 0]], Set[g, Coeff[P2x, x, 1]], Set[h, Coeff[P2x, x, 2]]}, Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[Power[b, 2], f], Multiply[-1, a, b, g], Multiply[Power[a, 2], h], Multiply[-1, Add[Multiply[2, b, d, f], Multiply[-1, b, c, g], Multiply[-1, a, d, g], Multiply[2, a, c, h]], x], Multiply[Add[Multiply[Power[d, 2], f], Multiply[-1, c, d, g], Multiply[Power[c, 2], h]], Power[x, 2]]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Multiply[2, Add[m, 1]]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]]
```

### 3.2.2 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution`. Current proof: `OSR.Rubi.rubi03_02_02Rule021PolynomialPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex`.
- Review: `FreeQ[p, x]`; `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.1.2 #35, `OSR.Rubi.rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules035To038BySubstitution` (similarity 0.68).

```
pattern:    Int[Multiply[Power[P2x_, m.], Power[Add[A., Multiply[B., Log[Multiply[e., Power[Add[a., Multiply[b., x_]], n.], Power[Add[c., Multiply[d., x_]], mn_]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B, n}, x], PolyQ[P2x, x, 2], EqQ[Add[n, mn], 0], IGtQ[n, 0], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[m], IGtQ[p, 0]}
result:     With[{Set[f, Coeff[P2x, x, 0]], Set[g, Coeff[P2x, x, 1]], Set[h, Coeff[P2x, x, 2]]}, Star[Add[Multiply[b, c], Multiply[-1, a, d]], Subst[Int[Multiply[Power[Add[Multiply[Power[b, 2], f], Multiply[-1, a, b, g], Multiply[Power[a, 2], h], Multiply[-1, Add[Multiply[2, b, d, f], Multiply[-1, b, c, g], Multiply[-1, a, d, g], Multiply[2, a, c, h]], x], Multiply[Add[Multiply[Power[d, 2], f], Multiply[-1, c, d, g], Multiply[Power[c, 2], h]], Power[x, 2]]], m], Power[Add[A, Multiply[B, Log[Multiply[e, Power[x, n]]]]], p], Power[Power[Add[b, Multiply[-1, d, x]], Multiply[2, Add[m, 1]]], -1]], x], x, Multiply[Add[a, Multiply[b, x]], Power[Add[c, Multiply[d, x]], -1]]]]]
```
