# Chapter01.Section01_01_02_14.ProofsPolynomialReductions: 1.1.2.14 P(x) (c+d x)^m (e+f x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_14/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.2.14 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_14Rule003PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_14Rule003PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Px_, Power[Add[c_, Multiply[d., x_]], m.], Power[Add[e_, Multiply[f., x_]], n.], Power[Add[a., Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n, p}, x], PolynomialQ[Px, x], LtQ[m, 0], Not[IntegerQ[n]], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, Add[c, Multiply[d, x]], x], Power[Add[c, Multiply[d, x]], Add[m, 1]], Power[Add[e, Multiply[f, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, Add[c, Multiply[d, x]], x], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Add[e, Multiply[f, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]]]
```

### 1.1.2.14 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_14Rule003PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_14Rule003PolynomialTimesTwoLinearPowersTimesQuadraticBinomialPowerExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.76).

```
pattern:    Int[Multiply[Px_, Power[Add[c_, Multiply[d., x_]], m.], Power[Add[e_, Multiply[f., x_]], n.], Power[Add[a., Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n, p}, x], PolynomialQ[Px, x], LtQ[m, 0], Not[IntegerQ[n]], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, Add[c, Multiply[d, x]], x], Power[Add[c, Multiply[d, x]], Add[m, 1]], Power[Add[e, Multiply[f, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, Add[c, Multiply[d, x]], x], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Add[e, Multiply[f, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]]]
```
