# Chapter01.Section01_02_01_08.ProofsPolynomialReductions: 1.2.1.8 P(x) (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_08/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.8 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.78).

```
pattern:    Int[Multiply[Px_, Power[Add[d., Multiply[e., x_]], m.], Power[Add[f., Multiply[g., x_]], n.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], PolynomialQ[Px, x], LtQ[m, 0], Not[IntegerQ[n]], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, Add[d, Multiply[e, x]], x], Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, Add[d, Multiply[e, x]], x], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```

### 1.2.1.8 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion`. Current proof: `OSR.Rubi.rubi01_02_01_08Rule003PolynomialTimesTwoLinearPowersTimesQuadraticPowerExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.4 #25, `OSR.Rubi.rubi01_01_02_04Rule025XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules023To025OfXPowerAndQuadraticBinomialPowerAndQuadraticBinomialByReduction` (similarity 0.78).

```
pattern:    Int[Multiply[Px_, Power[Add[d., Multiply[e., x_]], m.], Power[Add[f., Multiply[g., x_]], n.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], PolynomialQ[Px, x], LtQ[m, 0], Not[IntegerQ[n]], IntegersQ[Multiply[2, m], Multiply[2, n], Multiply[2, p]]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, Add[d, Multiply[e, x]], x], Power[Add[d, Multiply[e, x]], Add[m, 1]], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, Add[d, Multiply[e, x]], x], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[f, Multiply[g, x]], n], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]]]
```
