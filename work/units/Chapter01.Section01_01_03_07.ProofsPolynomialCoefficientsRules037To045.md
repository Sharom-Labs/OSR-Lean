# Chapter01.Section01_01_03_07.ProofsPolynomialCoefficientsRules037To045: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsPolynomialCoefficientsRules037To045.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.1.3.7 #45 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_real`.
- Review: `LeQ[Expon[P3, x], 3]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #29, `OSR.Rubi.rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules029To031OfLinearAndSqrtCubicBinomialInClosedForm` (similarity 0.61).
  Reason: For a = 0, the last condition gives b = 0, and the integrand has no value.

```
pattern:    Int[Multiply[P3_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, n}, x], PolyQ[P3, Power[x, Multiply[n, Power[2, -1]]], 3], ILtQ[p, -1]}
result:     With[{Set[A, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 0]], Set[B, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 1]], Set[C, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 2]], Set[D, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 3]]}, Add[Multiply[-1, x, Add[Multiply[b, A], Multiply[-1, a, C], Multiply[Add[Multiply[b, B], Multiply[-1, a, D]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, b, n, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[2, a, b, n, Add[p, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Simp[Add[Multiply[2, a, C], Multiply[-1, 2, b, A, Add[Multiply[n, Add[p, 1]], 1]], Multiply[Add[Multiply[a, D, Add[n, 2]], Multiply[-1, b, B, Add[Multiply[n, Add[Multiply[2, p], 3]], 2]]], Power[x, Multiply[n, Power[2, -1]]]]], x]], x]]]]]
```

### 1.1.3.7 #45 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule045PolynomialInXPowerTimesBinomialPowerReduction_holds_complex`.
- Review: `LeQ[Expon[P3, x], 3]`; `NeQ[a, 0]`; `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[Add[p, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #29, `OSR.Rubi.rubi01_01_03_07Rule029LinearOverSqrtCubicBinomialClosedForm_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules029To031OfLinearAndSqrtCubicBinomialInClosedForm` (similarity 0.61).
  Reason: For a = 0, the last condition gives b = 0, and the integrand has no value.

```
pattern:    Int[Multiply[P3_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, n}, x], PolyQ[P3, Power[x, Multiply[n, Power[2, -1]]], 3], ILtQ[p, -1]}
result:     With[{Set[A, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 0]], Set[B, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 1]], Set[C, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 2]], Set[D, Coeff[P3, Power[x, Multiply[n, Power[2, -1]]], 3]]}, Add[Multiply[-1, x, Add[Multiply[b, A], Multiply[-1, a, C], Multiply[Add[Multiply[b, B], Multiply[-1, a, D]], Power[x, Multiply[n, Power[2, -1]]]]], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[a, b, n, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[2, a, b, n, Add[p, 1]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Simp[Add[Multiply[2, a, C], Multiply[-1, 2, b, A, Add[Multiply[n, Add[p, 1]], 1]], Multiply[Add[Multiply[a, D, Add[n, 2]], Multiply[-1, b, B, Add[Multiply[n, Add[Multiply[2, p], 3]], 2]]], Power[x, Multiply[n, Power[2, -1]]]]], x]], x]]]]]
```

### 1.1.3.7 #37 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_real`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #44, `OSR.Rubi.rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.53).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Multiply[x_, Sqrt[Add[a_, Multiply[b., Power[x_, n_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, x], IGtQ[n, 0], NeQ[Coeff[Pq, x, 0], 0]}
result:     Add[Star[Coeff[Pq, x, 0], Int[Multiply[1, Power[Multiply[x, Sqrt[Add[a, Multiply[b, Power[x, n]]]]], -1]], x]], Int[Multiply[ExpandToSum[Multiply[Add[Pq, Multiply[-1, Coeff[Pq, x, 0]]], Power[x, -1]], x], Power[Sqrt[Add[a, Multiply[b, Power[x, n]]]], -1]], x]]
```

### 1.1.3.7 #37 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule037PolynomialOverProductOfXAndSqrtBinomialExpansion_holds_complex`.
- Review: `Lean statement's conditions: [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #44, `OSR.Rubi.rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.53).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Multiply[x_, Sqrt[Add[a_, Multiply[b., Power[x_, n_]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[Pq, x], IGtQ[n, 0], NeQ[Coeff[Pq, x, 0], 0]}
result:     Add[Star[Coeff[Pq, x, 0], Int[Multiply[1, Power[Multiply[x, Sqrt[Add[a, Multiply[b, Power[x, n]]]]], -1]], x]], Int[Multiply[ExpandToSum[Multiply[Add[Pq, Multiply[-1, Coeff[Pq, x, 0]]], Power[x, -1]], x], Power[Sqrt[Add[a, Multiply[b, Power[x, n]]]], -1]], x]]
```

### 1.1.3.7 #39 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_real`.
- Review: `IntegerQ[n]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.52).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, p}, x], PolyQ[Pq, x], IGtQ[n, 0], Equal[Expon[Pq, x], Add[n, Multiply[-1, 1]]]}
result:     Add[Star[Coeff[Pq, x, Add[n, Multiply[-1, 1]]], Int[Multiply[Power[x, Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]], Int[Multiply[ExpandToSum[Add[Pq, Multiply[-1, Coeff[Pq, x, Add[n, Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, 1]]]]], x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```

### 1.1.3.7 #39 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule039PolynomialTimesBinomialPowerExpansion_holds_complex`.
- Review: `IntegerQ[n]`; `GtQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.52).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, p}, x], PolyQ[Pq, x], IGtQ[n, 0], Equal[Expon[Pq, x], Add[n, Multiply[-1, 1]]]}
result:     Add[Star[Coeff[Pq, x, Add[n, Multiply[-1, 1]]], Int[Multiply[Power[x, Add[n, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]], Int[Multiply[ExpandToSum[Add[Pq, Multiply[-1, Coeff[Pq, x, Add[n, Multiply[-1, 1]]], Power[x, Add[n, Multiply[-1, 1]]]]], x], Power[Add[a, Multiply[b, Power[x, n]]], p]], x]]
```
