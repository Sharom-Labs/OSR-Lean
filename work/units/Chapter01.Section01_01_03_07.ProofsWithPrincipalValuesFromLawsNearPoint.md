# Chapter01.Section01_01_03_07.ProofsWithPrincipalValuesFromLawsNearPoint: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsWithPrincipalValuesFromLawsNearPoint.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

12 open tasks, easiest first.
### 1.1.3.7 #26 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `GtQ[Multiply[a, Power[b, -1]], 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]], Set[q, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Condition[Add[Star[Multiply[q, Add[A, Multiply[-1, B, q], Multiply[C, Power[q, 2]]], Power[Multiply[3, a], -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[q, Power[Multiply[3, a], -1]], Int[Multiply[Add[Multiply[q, Add[Multiply[2, A], Multiply[B, q], Multiply[-1, C, Power[q, 2]]]], Multiply[-1, Add[A, Multiply[-1, B, q], Multiply[-1, 2, C, Power[q, 2]]], x]], Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]], And[NeQ[Add[Multiply[a, Power[B, 3]], Multiply[-1, b, Power[A, 3]]], 0], NeQ[Add[A, Multiply[-1, B, q], Multiply[C, Power[q, 2]]], 0]]]]
```

### 1.1.3.7 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `GtQ[Multiply[a, Power[b, -1]], 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.62).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2], GtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]], Set[q, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Condition[Add[Star[Multiply[q, Add[A, Multiply[-1, B, q], Multiply[C, Power[q, 2]]], Power[Multiply[3, a], -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[q, Power[Multiply[3, a], -1]], Int[Multiply[Add[Multiply[q, Add[Multiply[2, A], Multiply[B, q], Multiply[-1, C, Power[q, 2]]]], Multiply[-1, Add[A, Multiply[-1, B, q], Multiply[-1, 2, C, Power[q, 2]]], x]], Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]], And[NeQ[Add[Multiply[a, Power[B, 3]], Multiply[-1, b, Power[A, 3]]], 0], NeQ[Add[A, Multiply[-1, B, q], Multiply[C, Power[q, 2]]], 0]]]]
```

### 1.1.3.7 #27 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `GtQ[Multiply[-1, a, Power[b, -1]], 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2], LtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]], Set[q, Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Condition[Add[Star[Multiply[q, Add[A, Multiply[B, q], Multiply[C, Power[q, 2]]], Power[Multiply[3, a], -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[q, Power[Multiply[3, a], -1]], Int[Multiply[Add[Multiply[q, Add[Multiply[2, A], Multiply[-1, B, q], Multiply[-1, C, Power[q, 2]]]], Multiply[Add[A, Multiply[B, q], Multiply[-1, 2, C, Power[q, 2]]], x]], Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]], And[NeQ[Add[Multiply[a, Power[B, 3]], Multiply[-1, b, Power[A, 3]]], 0], NeQ[Add[A, Multiply[B, q], Multiply[C, Power[q, 2]]], 0]]]]
```

### 1.1.3.7 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `GtQ[Multiply[-1, a, Power[b, -1]], 0]`; `NeQ[a, 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.61).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2], LtQ[Multiply[a, Power[b, -1]], 0]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]], Set[q, Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Condition[Add[Star[Multiply[q, Add[A, Multiply[B, q], Multiply[C, Power[q, 2]]], Power[Multiply[3, a], -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[q, Power[Multiply[3, a], -1]], Int[Multiply[Add[Multiply[q, Add[Multiply[2, A], Multiply[-1, B, q], Multiply[-1, C, Power[q, 2]]]], Multiply[Add[A, Multiply[B, q], Multiply[-1, 2, C, Power[q, 2]]], x]], Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]], And[NeQ[Add[Multiply[a, Power[B, 3]], Multiply[-1, b, Power[A, 3]]], 0], NeQ[Add[A, Multiply[B, q], Multiply[C, Power[q, 2]]], 0]]]]
```

### 1.1.3.7 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[Power[Multiply[-1, a, Power[b, -1]], Power[3, -1]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Power[Multiply[-1, a, Power[b, -1]], Power[3, -1]], 2], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.57).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Rt[Multiply[-1, a, Power[b, -1]], 3]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[Rt[Multiply[-1, a, Power[b, -1]], 3], B], Multiply[-1, 2, Power[Rt[Multiply[-1, a, Power[b, -1]], 3], 2], C]], 0]]]
```

### 1.1.3.7 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule022PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[Power[Multiply[-1, a, Power[b, -1]], Power[3, -1]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Power[Multiply[-1, a, Power[b, -1]], Power[3, -1]], 2], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.57).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Rt[Multiply[-1, a, Power[b, -1]], 3]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[Rt[Multiply[-1, a, Power[b, -1]], 3], B], Multiply[-1, 2, Power[Rt[Multiply[-1, a, Power[b, -1]], 3], 2], C]], 0]]]
```

### 1.1.3.7 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[-1, Power[Multiply[a, Power[b, -1]], Power[3, -1]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Power[Multiply[a, Power[b, -1]], Power[3, -1]], 2], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.56).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Rt[Multiply[a, Power[b, -1]], 3]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[-1, Rt[Multiply[a, Power[b, -1]], 3], B], Multiply[-1, 2, Power[Rt[Multiply[a, Power[b, -1]], 3], 2], C]], 0]]]
```

### 1.1.3.7 #20 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule020PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[-1, Power[Multiply[a, Power[b, -1]], Power[3, -1]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Power[Multiply[a, Power[b, -1]], Power[3, -1]], 2], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.56).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Rt[Multiply[a, Power[b, -1]], 3]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[-1, Rt[Multiply[a, Power[b, -1]], 3], B], Multiply[-1, 2, Power[Rt[Multiply[a, Power[b, -1]], 3], 2], C]], 0]]]
```

### 1.1.3.7 #21 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[-1, a, Power[b, -1]], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.55).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[-1, a, Power[b, -1]], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule021PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[-1, a, Power[b, -1]], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.55).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[Power[Multiply[-1, a, Power[b, -1]], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[-1, a, Power[b, -1]], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #19 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[-1, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[a, Power[b, -1]], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[-1, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[a, Power[b, -1]], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #19 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule019PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Coeff[P2, x, 0], Multiply[-1, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[a, Power[b, -1]], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[A, Multiply[-1, Power[Multiply[a, Power[b, -1]], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[a, Power[b, -1]], Multiply[2, Power[3, -1]]], C]], 0]]]
```
