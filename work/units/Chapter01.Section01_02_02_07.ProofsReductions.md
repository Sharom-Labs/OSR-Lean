# Chapter01.Section01_02_02_07.ProofsReductions: 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_07/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.2.7 #12 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #18, `OSR.Rubi.rubi01_02_02_07Rule018QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], NeQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Add[Multiply[Add[Multiply[B, d], Multiply[A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[-1, Add[Multiply[B, d], Multiply[-1, A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[Add[d, Multiply[-1, e, Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]
```

### 1.2.2.7 #12 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #18, `OSR.Rubi.rubi01_02_02_07Rule018QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (same family).

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, A, B}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], NeQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Add[Multiply[Add[Multiply[B, d], Multiply[A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[-1, Add[Multiply[B, d], Multiply[-1, A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[Add[d, Multiply[-1, e, Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1]], x]]]
```

### 1.2.2.7 #11 (4.16.1), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #17, `OSR.Rubi.rubi01_02_02_07Rule017QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], NeQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Add[Multiply[Add[Multiply[B, d], Multiply[A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[-1, Add[Multiply[B, d], Multiply[-1, A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[Add[d, Multiply[-1, e, Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]
```

### 1.2.2.7 #11 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion`. Current proof: `OSR.Rubi.rubi01_02_02_07Version4_16Rule011QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.7 #17, `OSR.Rubi.rubi01_02_02_07Rule017QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (same family).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., Power[x_, 2]]], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, A, B}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, a, Power[e, 2]]], 0], NeQ[Add[Multiply[B, d], Multiply[A, e]], 0]}
result:     Add[Multiply[Add[Multiply[B, d], Multiply[A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[1, Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], x]], Multiply[-1, Add[Multiply[B, d], Multiply[-1, A, e]], Power[Multiply[2, d, e], -1], Int[Multiply[Add[d, Multiply[-1, e, Power[x, 2]]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1]], x]]]
```
