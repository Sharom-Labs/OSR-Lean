# Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules110To113OfXPowerAndBinomialPowerByRewriting: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsLocallyConstantFactorRules110To113OfXPowerAndBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.4 #110 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[mn, Multiply[-1, n]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #55, `OSR.Rubi.rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules055To074OfXPowerByReduction` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Multiply[f_, x_], m_], Power[Add[d_, Multiply[e., Power[x_, mn.]]], q.], Power[Add[a., Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[mn, Multiply[-1, n]]}
result:     Star[Multiply[Power[f, IntPart[m]], Power[Multiply[f, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, mn]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #113 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `Or[NeQ[a, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[a_, Multiply[b., Power[x_, mn_]], Multiply[c., Power[x_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, p, q}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[x, Multiply[n, FracPart[p]]], Power[Add[a, Multiply[b, Power[Power[x, n], -1]], Multiply[c, Power[x, n]]], FracPart[p]], Power[Power[Add[b, Multiply[a, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, p]]], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[b, Multiply[a, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```
