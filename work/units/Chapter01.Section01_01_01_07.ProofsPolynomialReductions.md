# Chapter01.Section01_01_01_07.ProofsPolynomialReductions: 1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q

File: `OSR/Rubi/Chapter01/Section01_01_01_07/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.1.1.7 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion`. Current proof: `OSR.Rubi.rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n.], Power[Add[e., Multiply[f., x_]], p.], Power[Add[g., Multiply[h., x_]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n, p, q}, x], PolyQ[Px, x]}
result:     Add[Star[PolynomialRemainder[Px, Add[a, Multiply[b, x]], x], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]], Int[Multiply[PolynomialQuotient[Px, Add[a, Multiply[b, x]], x], Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]]
```

### 1.1.1.7 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion`. Current proof: `OSR.Rubi.rubi01_01_01_07Rule017PolynomialTimesFourLinearPowersExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.75).

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n.], Power[Add[e., Multiply[f., x_]], p.], Power[Add[g., Multiply[h., x_]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n, p, q}, x], PolyQ[Px, x]}
result:     Add[Star[PolynomialRemainder[Px, Add[a, Multiply[b, x]], x], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]], Int[Multiply[PolynomialQuotient[Px, Add[a, Multiply[b, x]], x], Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]]
```

### 1.1.1.7 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion`. Current proof: `OSR.Rubi.rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n.], Power[Add[e., Multiply[f., x_]], p.], Power[Add[g., Multiply[h., x_]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n, p, q}, x], PolyQ[Px, x], EqQ[m, -1]}
result:     Add[Star[PolynomialRemainder[Px, Add[a, Multiply[b, x]], x], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]], Int[Multiply[PolynomialQuotient[Px, Add[a, Multiply[b, x]], x], Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]]
```

### 1.1.1.7 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion`. Current proof: `OSR.Rubi.rubi01_01_01_07Rule016PolynomialTimesFourLinearPowersExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.73).

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., x_]], m.], Power[Add[c., Multiply[d., x_]], n.], Power[Add[e., Multiply[f., x_]], p.], Power[Add[g., Multiply[h., x_]], q.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, n, p, q}, x], PolyQ[Px, x], EqQ[m, -1]}
result:     Add[Star[PolynomialRemainder[Px, Add[a, Multiply[b, x]], x], Int[Multiply[Power[Add[a, Multiply[b, x]], m], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]], Int[Multiply[PolynomialQuotient[Px, Add[a, Multiply[b, x]], x], Power[Add[a, Multiply[b, x]], Add[m, 1]], Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Add[g, Multiply[h, x]], q]], x]]
```
