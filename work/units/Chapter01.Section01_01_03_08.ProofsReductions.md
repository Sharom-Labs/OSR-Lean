# Chapter01.Section01_01_03_08.ProofsReductions: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.8 #1 (release), real — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule001XPowerTimesXPowerSumOverBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule001XPowerTimesXPowerSumOverBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[q, Multiply[n, Power[4, -1]]]`; `EqQ[r, Multiply[3, n, Power[4, -1]]]`; `EqQ[Add[Multiply[4, m], Multiply[-1, n], 4], 0]`; `EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]`; `NeQ[h, 0]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.37).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[e_, Multiply[f., Power[x_, q.]], Multiply[g., Power[x_, r.]], Multiply[h., Power[x_, n.]]], Power[Power[Add[a_, Multiply[c., Power[x_, n.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, e, f, g, h, m, n}, x], EqQ[q, Multiply[n, Power[4, -1]]], EqQ[r, Multiply[3, n, Power[4, -1]]], EqQ[Add[Multiply[4, m], Multiply[-1, n], 4], 0], EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]}
result:     Multiply[-1, Add[Multiply[2, a, g], Multiply[4, a, h, Power[x, Multiply[n, Power[4, -1]]]], Multiply[-1, 2, c, f, Power[x, Multiply[n, Power[2, -1]]]]], Power[Multiply[a, c, n, Sqrt[Add[a, Multiply[c, Power[x, n]]]]], -1]]
```

### 1.1.3.8 #1 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_01_03_08Rule001XPowerTimesXPowerSumOverBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi01_01_03_08Rule001XPowerTimesXPowerSumOverBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[q, Multiply[n, Power[4, -1]]]`; `EqQ[r, Multiply[3, n, Power[4, -1]]]`; `EqQ[Add[Multiply[4, m], Multiply[-1, n], 4], 0]`; `EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]`; `NeQ[h, 0]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.8 #14, `OSR.Rubi.rubi01_01_03_08Rule014XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_08.ProofsSymbolicExponents` (similarity 0.37).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[e_, Multiply[f., Power[x_, q.]], Multiply[g., Power[x_, r.]], Multiply[h., Power[x_, n.]]], Power[Power[Add[a_, Multiply[c., Power[x_, n.]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, e, f, g, h, m, n}, x], EqQ[q, Multiply[n, Power[4, -1]]], EqQ[r, Multiply[3, n, Power[4, -1]]], EqQ[Add[Multiply[4, m], Multiply[-1, n], 4], 0], EqQ[Add[Multiply[c, e], Multiply[a, h]], 0]}
result:     Multiply[-1, Add[Multiply[2, a, g], Multiply[4, a, h, Power[x, Multiply[n, Power[4, -1]]]], Multiply[-1, 2, c, f, Power[x, Multiply[n, Power[2, -1]]]]], Power[Multiply[a, c, n, Sqrt[Add[a, Multiply[c, Power[x, n]]]]], -1]]
```
