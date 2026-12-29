# Chapter01.Section01_02_02_04.ProofsReductions: 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_04/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.2.4 #99 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #88, `OSR.Rubi.rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.74).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, e, Add[m, 1]], Multiply[b, d, Add[m, 2]], Multiply[Add[Multiply[b, e, Add[m, 2]], Multiply[c, d, Add[m, 3]]], Power[x, 2]], Multiply[c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.4 #99 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule099XPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #88, `OSR.Rubi.rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.74).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, e, Add[m, 1]], Multiply[b, d, Add[m, 2]], Multiply[Add[Multiply[b, e, Add[m, 2]], Multiply[c, d, Add[m, 3]]], Power[x, 2]], Multiply[c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.4 #100 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_real`.
- Review: `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #88, `OSR.Rubi.rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.69).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, e, Add[m, 1]], Multiply[c, d, Add[m, 3], Power[x, 2]], Multiply[c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```

### 1.2.2.4 #100 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_04Rule100XPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialReduction_holds_complex`.
- Review: `NeQ[d, 0]`; `NeQ[a, 0]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #88, `OSR.Rubi.rubi01_02_02_04Rule088XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.69).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], ILtQ[Multiply[m, Power[2, -1]], 0]}
result:     Add[Multiply[Power[x, Add[m, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[a, d, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[a, d, Add[m, 1]], -1]], Int[Multiply[Power[x, Add[m, 2]], Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]]], -1], Simp[Add[Multiply[a, e, Add[m, 1]], Multiply[c, d, Add[m, 3], Power[x, 2]], Multiply[c, e, Add[m, 3], Power[x, 4]]], x]], x]]]]
```
