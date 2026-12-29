# Chapter01.Section01_01_02_06.ProofsLocallyConstantFactor: 1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r

File: `OSR/Rubi/Chapter01/Section01_01_02_06/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.2.6 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_02_06Rule002TwoXPowersTimesTwoQuadraticBinomialPowersRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter01.Section01_01_02_06.StatedLocallyConstantFactor.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.5 #9, `OSR.Rubi.rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules002To009OfBinomialByExpansion` (similarity 0.8).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], m.], Power[Multiply[b., Power[x_, 2.0]], p.], Power[Add[c., Multiply[d., Power[x_, 2]]], q.], Power[Add[e., Multiply[f., Power[x_, 2]]], r.]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, f, g, m, p, q, r}, x]}
result:     Star[Multiply[Power[Multiply[g, x], m], Power[Multiply[b, Power[x, 2]], p], Power[Power[x, Add[m, Multiply[2, p]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[2, p]]], Power[Add[c, Multiply[d, Power[x, 2]]], q], Power[Add[e, Multiply[f, Power[x, 2]]], r]], x]]
```
