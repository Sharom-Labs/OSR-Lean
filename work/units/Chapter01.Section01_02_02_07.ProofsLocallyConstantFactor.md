# Chapter01.Section01_02_02_07.ProofsLocallyConstantFactor: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

6 open tasks, easiest first.
### 1.2.2.7 #13 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[A, 2]], Multiply[-1, b, A, B], Multiply[a, Power[B, 2]]], 0]`; `NeQ[B, 0]`; `NeQ[A, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #15, `OSR.Rubi.rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsVersion4_16Rules010To016` (similarity 0.83).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[A, 2]], Multiply[-1, b, A, B], Multiply[a, Power[B, 2]]], 0]}
result:     Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Int[Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]]], -1]], x]]
```

### 1.2.2.7 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[A, 2]], Multiply[-1, b, A, B], Multiply[a, Power[B, 2]]], 0]`; `NeQ[B, 0]`; `NeQ[A, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #21, `OSR.Rubi.rubi01_02_02_07Rule021QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.8).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], EqQ[Add[Multiply[c, Power[A, 2]], Multiply[-1, b, A, B], Multiply[a, Power[B, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]]], -1]], x]]
```

### 1.2.2.7 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[A, 2]], Multiply[a, Power[B, 2]]], 0]`; `NeQ[B, 0]`; `NeQ[A, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #21, `OSR.Rubi.rubi01_02_02_07Rule021QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B}, x], EqQ[Add[Multiply[c, Power[A, 2]], Multiply[a, Power[B, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]]], -1]], x]]
```

### 1.2.2.7 #14 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[A, 2]], Multiply[a, Power[B, 2]]], 0]`; `NeQ[B, 0]`; `NeQ[A, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #21, `OSR.Rubi.rubi01_02_02_07Rule021QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[A, 2]], Multiply[a, Power[B, 2]]], 0]}
result:     Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Int[Multiply[Sqrt[Add[A, Multiply[B, Power[x, 2]]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[Multiply[a, Power[A, -1]], Multiply[c, Power[x, 2], Power[B, -1]]]]], -1]], x]]
```

### 1.2.2.7 #5 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #15, `OSR.Rubi.rubi01_02_02_07Version4_16Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsVersion4_16Rules010To016` (similarity 0.63).

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Or[PolyQ[Px, Power[x, 2]], MatchQ[Px, Condition[Power[Add[f_, Multiply[g., Power[x, 2]]], r.], FreeQ[{f, g, r}, x]]]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[x, 2], Power[e, -1]]], FracPart[p]]], -1], Int[Multiply[Px, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, q]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], Power[x, 2]]], p]], x]]
```

### 1.2.2.7 #6 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #21, `OSR.Rubi.rubi01_02_02_07Rule021QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.55).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Px_, Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, p, q}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Or[PolyQ[Px, Power[x, 2]], MatchQ[Px, Condition[Power[Add[f_, Multiply[g., Power[x, 2]]], r.], FreeQ[{f, g, r}, x]]]]}
result:     Multiply[Power[Add[a, Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[x, 2], Power[e, -1]]], FracPart[p]]], -1], Int[Multiply[Px, Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, q]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], Power[x, 2]]], p]], x]]
```
