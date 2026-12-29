# Chapter01.Section01_01_03_05.ProofsLocallyConstantFactor: 1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r

File: `OSR/Rubi/Chapter01/Section01_01_03_05/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.3.5 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_05Rule019ThreeBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_05Rule019ThreeBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.5 #9, `OSR.Rubi.rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules002To009OfBinomialByExpansion` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Power[x_, n.]]], p.], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q_], Power[Add[e_, Multiply[f., Power[x_, n.]]], r.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, n, p, q, r}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[q]]}
result:     Star[Multiply[Power[x, Multiply[n, FracPart[q]]], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[d, Multiply[c, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q], Power[Add[e, Multiply[f, Power[x, n]]], r], Power[Power[x, Multiply[n, q]], -1]], x]]
```
