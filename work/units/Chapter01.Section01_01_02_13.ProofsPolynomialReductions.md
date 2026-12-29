# Chapter01.Section01_01_02_13.ProofsPolynomialReductions: 1.1.2.13 P(x) (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_13/ProofsPolynomialReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.1.2.13 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_real`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #93, `OSR.Rubi.rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.82).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Px_, Power[Multiply[Sqrt[Add[c_, Multiply[d., x_]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolynomialQ[Px, x], LtQ[m, -1]}
result:     With[{Set[Px0, Coefficient[Px, x, 0]]}, Add[Multiply[Px0, Power[Multiply[e, x], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Multiply[a, c, e, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, c, e, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, 1]], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]], -1], ExpandToSum[Add[Multiply[2, a, c, Add[m, 1], Add[Px, Multiply[-1, Px0]], Power[x, -1]], Multiply[-1, Px0, Add[Multiply[a, d, Add[Multiply[2, m], 3]], Multiply[2, b, c, Add[m, 2], x], Multiply[b, d, Add[Multiply[2, m], 5], Power[x, 2]]]]], x]], x]]]]
```

### 1.1.2.13 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_01_02_13Rule003XPowerTimesPolynomialOverProductOfSqrtLinearAndSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #93, `OSR.Rubi.rubi01_01_02_09Rule093LinearPowerTimesSqrtQuadraticBinomialOverSqrtLinearReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsReductionsWeakestRules088To093WithPowersOfLinearAndQuadraticBinomial` (similarity 0.82).
  Reason: For the other parameters a denominator of the result is 0, or the integrand is 0 everywhere.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Px_, Power[Multiply[Sqrt[Add[c_, Multiply[d., x_]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], PolynomialQ[Px, x], LtQ[m, -1]}
result:     With[{Set[Px0, Coefficient[Px, x, 0]]}, Add[Multiply[Px0, Power[Multiply[e, x], Add[m, 1]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Multiply[a, c, e, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a, c, e, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[e, x], Add[m, 1]], Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]], -1], ExpandToSum[Add[Multiply[2, a, c, Add[m, 1], Add[Px, Multiply[-1, Px0]], Power[x, -1]], Multiply[-1, Px0, Add[Multiply[a, d, Add[Multiply[2, m], 3]], Multiply[2, b, c, Add[m, 2], x], Multiply[b, d, Add[Multiply[2, m], 5], Power[x, 2]]]]], x]], x]]]]
```

### 1.1.2.13 #2 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.5 #23, `OSR.Rubi.rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule023LinearTimesTwoQuadraticBinomialPowersExpansion` (similarity 0.83).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Px_, Power[Add[c_, Multiply[d., x_]], n.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], PolynomialQ[Px, x]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, x, x], Power[Add[c, Multiply[d, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, x, x], Int[Multiply[Power[Add[c, Multiply[d, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[x, -1]], x]]]
```

### 1.1.2.13 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_13Rule002PolynomialTimesLinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.5 #23, `OSR.Rubi.rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule023LinearTimesTwoQuadraticBinomialPowersExpansion` (similarity 0.83).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Px_, Power[Add[c_, Multiply[d., x_]], n.], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x], PolynomialQ[Px, x]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, x, x], Power[Add[c, Multiply[d, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, x, x], Int[Multiply[Power[Add[c, Multiply[d, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p], Power[x, -1]], x]]]
```

### 1.1.2.13 #6 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #87, `OSR.Rubi.rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules085To101ByRewriting` (similarity 0.8).

```
pattern:    Int[Multiply[Px_, Power[Multiply[e., x_], m.], Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], PolynomialQ[Px, x], LtQ[n, 0]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, Add[c, Multiply[d, x]], x], Power[Multiply[e, x], m], Power[Add[c, Multiply[d, x]], Add[n, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, Add[c, Multiply[d, x]], x], Int[Multiply[Power[Multiply[e, x], m], Power[Add[c, Multiply[d, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]]]
```

### 1.1.2.13 #6 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_02_13Rule006PolynomialTimesXPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #87, `OSR.Rubi.rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules085To101ByRewriting` (similarity 0.8).

```
pattern:    Int[Multiply[Px_, Power[Multiply[e., x_], m.], Power[Add[c_, Multiply[d., x_]], n_], Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], PolynomialQ[Px, x], LtQ[n, 0]}
result:     Add[Int[Multiply[PolynomialQuotient[Px, Add[c, Multiply[d, x]], x], Power[Multiply[e, x], m], Power[Add[c, Multiply[d, x]], Add[n, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x], Star[PolynomialRemainder[Px, Add[c, Multiply[d, x]], x], Int[Multiply[Power[Multiply[e, x], m], Power[Add[c, Multiply[d, x]], n], Power[Add[a, Multiply[b, Power[x, 2]]], p]], x]]]
```
