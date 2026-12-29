# Chapter01.Section01_02_02_08.ProofsReductions: 1.2.2.8 P(x) (d+e x)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_08/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.2.8 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule004LinearPowerOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule004LinearPowerOverSqrtQuarticBinomialReduction_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0]`; `NeQ[Add[q, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0], ILtQ[q, -1]}
result:     Add[Multiply[Power[e, 3], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[c, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[Power[d, 3], Add[q, 1]], Multiply[-1, Power[d, 2], e, Add[q, 1], x], Multiply[d, Power[e, 2], Add[q, 1], Power[x, 2]], Multiply[-1, Power[e, 3], Add[q, 3], Power[x, 3]]], x]], x]]]
```

### 1.2.2.8 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule004LinearPowerOverSqrtQuarticBinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule004LinearPowerOverSqrtQuarticBinomialReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0]`; `NeQ[Add[q, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #13, `OSR.Rubi.rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]], 0], ILtQ[q, -1]}
result:     Add[Multiply[Power[e, 3], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[c, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[Power[d, 3], Add[q, 1]], Multiply[-1, Power[d, 2], e, Add[q, 1], x], Multiply[d, Power[e, 2], Add[q, 1], Power[x, 2]], Multiply[-1, Power[e, 3], Add[q, 3], Power[x, 3]]], x]], x]]]
```

### 1.2.2.8 #3 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule003LinearPowerOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule003LinearPowerOverSqrtQuarticTrinomialReduction_holds_real`.
- Review: `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0]`; `NeQ[Add[q, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0], ILtQ[q, -1]}
result:     Add[Multiply[Power[e, 3], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[1, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[b, Power[e, 2]]]], Multiply[-1, e, Add[Multiply[c, Power[d, 2], Add[q, 1]], Multiply[b, Power[e, 2], Add[q, 2]]], x], Multiply[c, d, Power[e, 2], Add[q, 1], Power[x, 2]], Multiply[-1, c, Power[e, 3], Add[q, 3], Power[x, 3]]], x]], x]]]
```

### 1.2.2.8 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_08Rule003LinearPowerOverSqrtQuarticTrinomialReduction`. Current proof: `OSR.Rubi.rubi01_02_02_08Rule003LinearPowerOverSqrtQuarticTrinomialReduction_holds_complex`.
- Review: `NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0]`; `NeQ[Add[q, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #77, `OSR.Rubi.rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], q_], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]], 0], ILtQ[q, -1]}
result:     Add[Multiply[Power[e, 3], Power[Add[d, Multiply[e, x]], Add[q, 1]], Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Star[Multiply[1, Power[Multiply[Add[q, 1], Add[Multiply[c, Power[d, 4]], Multiply[b, Power[d, 2], Power[e, 2]], Multiply[a, Power[e, 4]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], Add[q, 1]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1], Simp[Add[Multiply[d, Add[q, 1], Add[Multiply[c, Power[d, 2]], Multiply[b, Power[e, 2]]]], Multiply[-1, e, Add[Multiply[c, Power[d, 2], Add[q, 1]], Multiply[b, Power[e, 2], Add[q, 2]]], x], Multiply[c, d, Power[e, 2], Add[q, 1], Power[x, 2]], Multiply[-1, c, Power[e, 3], Add[q, 3], Power[x, 3]]], x]], x]]]
```
