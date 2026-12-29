# Chapter01.Section01_01_03_07.ProofsWithPrincipalValuesByRotation: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsWithPrincipalValuesByRotation.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 1.1.3.7 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[b, Multiply[2, Power[3, -1]]]], Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.58).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Power[b, Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[b, Multiply[2, Power[3, -1]]]], Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule017PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[b, Multiply[2, Power[3, -1]]]], Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.58).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Power[b, Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[b, Multiply[2, Power[3, -1]]]], Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.58).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule018PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.58).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[-1, C, Power[b, -1]], Int[Multiply[1, Power[Add[q, Multiply[-1, x]], -1]], x]], Star[Multiply[Add[B, Multiply[-1, C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[-1, Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.57).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[-1, Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule016PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[-1, Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #13, `OSR.Rubi.rubi01_01_03_07Rule013LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.57).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[Multiply[-1, b], Multiply[2, Power[3, -1]]]], Multiply[-1, Power[Multiply[-1, a], Multiply[1, Power[3, -1]]], Power[Multiply[-1, b], Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[Multiply[-1, a], Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #15 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_real`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[b, Multiply[2, Power[3, -1]]]], Multiply[-1, Power[a, Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Power[b, Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[b, Multiply[2, Power[3, -1]]]], Multiply[-1, Power[a, Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], C]], 0]]]
```

### 1.1.3.7 #15 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule015PolynomialOverCubicBinomialExpansion_holds_complex`.
- Review: `LeQ[Expon[P2, x], 2]`; `NeQ[b, 0]`; `EqQ[Add[Multiply[Coeff[P2, x, 0], Power[b, Multiply[2, Power[3, -1]]]], Multiply[-1, Power[a, Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], Coeff[P2, x, 1]], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], Coeff[P2, x, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #12, `OSR.Rubi.rubi01_01_03_07Rule012LinearOverCubicBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules012To032OfLinearByExpansion` (similarity 0.54).

```
pattern:    Int[Multiply[P2_, Power[Add[a_, Multiply[b., Power[x_, 3]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b}, x], PolyQ[P2, x, 2]}
result:     With[{Set[A, Coeff[P2, x, 0]], Set[B, Coeff[P2, x, 1]], Set[C, Coeff[P2, x, 2]]}, Condition[With[{Set[q, Multiply[Power[a, Multiply[1, Power[3, -1]]], Power[Power[b, Multiply[1, Power[3, -1]]], -1]]]}, Add[Star[Multiply[C, Power[b, -1]], Int[Multiply[1, Power[Add[q, x], -1]], x]], Star[Multiply[Add[B, Multiply[C, q]], Power[b, -1]], Int[Multiply[1, Power[Add[Power[q, 2], Multiply[-1, q, x], Power[x, 2]], -1]], x]]]], EqQ[Add[Multiply[A, Power[b, Multiply[2, Power[3, -1]]]], Multiply[-1, Power[a, Multiply[1, Power[3, -1]]], Power[b, Multiply[1, Power[3, -1]]], B], Multiply[-1, 2, Power[a, Multiply[2, Power[3, -1]]], C]], 0]]]
```
