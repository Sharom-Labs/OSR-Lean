# Chapter01.Section01_02_03_03.ProofsReductions: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsReductions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.3 #8 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[b, e, Add[Multiply[n, p], 1]], Multiply[-1, c, d, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]]], 0]`; `NeQ[c, 0]`; `NeQ[Add[n, Multiply[2, n, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #22, `OSR.Rubi.rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion` (similarity 0.59).

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[p]], NeQ[Add[Multiply[n, Add[Multiply[2, p], 1]], 1], 0], EqQ[Add[Multiply[b, e, Add[Multiply[n, p], 1]], Multiply[-1, c, d, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]]], 0]}
result:     Multiply[e, Power[x, Add[Multiply[-1, n], 1]], Power[Add[Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]], -1]]
```

### 1.2.3.3 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule008BinomialTimesPowerOfXPowerSumClosedForm_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[b, e, Add[Multiply[n, p], 1]], Multiply[-1, c, d, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]]], 0]`; `NeQ[c, 0]`; `NeQ[Add[n, Multiply[2, n, p], 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #22, `OSR.Rubi.rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsRules018To022OfBinomialByExpansion` (similarity 0.59).

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, n_]]], Power[Add[Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, n, p}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[p]], NeQ[Add[Multiply[n, Add[Multiply[2, p], 1]], 1], 0], EqQ[Add[Multiply[b, e, Add[Multiply[n, p], 1]], Multiply[-1, c, d, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]]], 0]}
result:     Multiply[e, Power[x, Add[Multiply[-1, n], 1]], Power[Add[Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Add[Multiply[n, Add[Multiply[2, p], 1]], 1]], -1]]
```
