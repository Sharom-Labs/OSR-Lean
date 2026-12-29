# Chapter04.Section04_03_11.ProofsRules019To020OfXPowerByRewriting: 4.3.11 (e x)^m (a+b tan(c+d x^n))^p

File: `OSR/Rubi/Chapter04/Section04_03_11/ProofsRules019To020OfXPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 4.3.11 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.5 #23, `OSR.Rubi.rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule023LinearTimesTwoQuadraticBinomialPowersExpansion` (similarity 0.67).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[e_, x_], m.], Power[Add[a., Multiply[b., Tan[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x]}
result:     Star[Multiply[Power[e, IntPart[m]], Power[Multiply[e, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Tan[Add[c, Multiply[d, Power[x, n]]]]]], p]], x]]
```

### 4.3.11 #20 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.5 #23, `OSR.Rubi.rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule023LinearTimesTwoQuadraticBinomialPowersExpansion` (similarity 0.67).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[e_, x_], m.], Power[Add[a., Multiply[b., Cot[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p}, x]}
result:     Star[Multiply[Power[e, IntPart[m]], Power[Multiply[e, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Cot[Add[c, Multiply[d, Power[x, n]]]]]], p]], x]]
```
