# Chapter01.Section01_02_03_06.ProofsReductions: 1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_06/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.6 #7 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule007XPowerTimesXPowerSumOverTrinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule007XPowerTimesXPowerSumOverTrinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[q, Multiply[n, Power[2, -1]]]`; `EqQ[r, Multiply[3, n, Power[2, -1]]]`; `EqQ[s, Multiply[2, n]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, m], Multiply[-1, n], 2], 0]`; `EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]`; `NeQ[h, 0]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #63, `OSR.Rubi.rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Add[e_, Multiply[f., Power[x_, q.]], Multiply[g., Power[x_, r.]], Multiply[h., Power[x_, s.]]], Power[Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, f, g, h, m, n}, x], EqQ[n2, Multiply[2, n]], EqQ[q, Multiply[n, Power[2, -1]]], EqQ[r, Multiply[3, n, Power[2, -1]]], EqQ[s, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, m], Multiply[-1, n], 2], 0], EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]}
result:     Multiply[-1, Add[Multiply[2, c, Add[Multiply[b, f], Multiply[-1, 2, a, g]]], Multiply[2, h, Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[x, Multiply[n, Power[2, -1]]]], Multiply[2, c, Add[Multiply[2, c, f], Multiply[-1, b, g]], Power[x, n]]], Power[Multiply[c, n, Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]]]], -1]]
```

### 1.2.3.6 #7 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule007XPowerTimesXPowerSumOverTrinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule007XPowerTimesXPowerSumOverTrinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[q, Multiply[n, Power[2, -1]]]`; `EqQ[r, Multiply[3, n, Power[2, -1]]]`; `EqQ[s, Multiply[2, n]]`; `NeQ[Add[Power[b, 2], Multiply[-4, a, c]], 0]`; `EqQ[Add[Multiply[2, m], Multiply[-1, n], 2], 0]`; `EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]`; `NeQ[h, 0]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #63, `OSR.Rubi.rubi01_02_02_04Version4_16Rule063XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Add[e_, Multiply[f., Power[x_, q.]], Multiply[g., Power[x_, r.]], Multiply[h., Power[x_, s.]]], Power[Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, e, f, g, h, m, n}, x], EqQ[n2, Multiply[2, n]], EqQ[q, Multiply[n, Power[2, -1]]], EqQ[r, Multiply[3, n, Power[2, -1]]], EqQ[s, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, m], Multiply[-1, n], 2], 0], EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]}
result:     Multiply[-1, Add[Multiply[2, c, Add[Multiply[b, f], Multiply[-1, 2, a, g]]], Multiply[2, h, Add[Power[b, 2], Multiply[-1, 4, a, c]], Power[x, Multiply[n, Power[2, -1]]]], Multiply[2, c, Add[Multiply[2, c, f], Multiply[-1, b, g]], Power[x, n]]], Power[Multiply[c, n, Add[Power[b, 2], Multiply[-1, 4, a, c]], Sqrt[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]]]], -1]]
```
