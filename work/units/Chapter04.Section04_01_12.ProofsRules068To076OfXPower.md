# Chapter04.Section04_01_12.ProofsRules068To076OfXPower: 4.1.12 (e x)^m (a+b sin(c+d x^n))^p

File: `OSR/Rubi/Chapter04/Section04_01_12/ProofsRules068To076OfXPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 4.1.12 #68 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting`. Current proof: `OSR.Rubi.rubi04_01_12Rule068XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #42, `OSR.Rubi.rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules027To042ByExpansion` (similarity 0.67).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[e_, x_], m_], Power[Add[a., Multiply[b., Cos[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m}, x], IntegerQ[p], FractionQ[n]}
result:     Star[Multiply[Power[e, IntPart[m]], Power[Multiply[e, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Cos[Add[c, Multiply[d, Power[x, n]]]]]], p]], x]]
```

### 4.1.12 #72 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting`. Current proof: `OSR.Rubi.rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #42, `OSR.Rubi.rubi04_01_12Rule042XPowerTimesSquareOfCosOfBinomialExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules027To042ByExpansion` (similarity 0.57).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[e_, x_], m_], Power[Add[a., Multiply[b., Cos[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n}, x], IntegerQ[p], NeQ[m, -1], IGtQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[e, IntPart[m]], Power[Multiply[e, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Cos[Add[c, Multiply[d, Power[x, n]]]]]], p]], x]]
```

### 4.1.12 #71 (release), real — make the condition exact (hard)

- Rule: `integration.rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting`. Current proof: `OSR.Rubi.rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[e, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 4.1.12 #41, `OSR.Rubi.rubi04_01_12Rule041XPowerTimesSquareOfSinOfBinomialExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules027To042ByExpansion` (similarity 0.52).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Power[Multiply[e_, x_], m_], Power[Add[a., Multiply[b., Sin[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n}, x], IntegerQ[p], NeQ[m, -1], IGtQ[Simplify[Multiply[n, Power[Add[m, 1], -1]]], 0], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[e, IntPart[m]], Power[Multiply[e, x], FracPart[m]], Power[Power[x, FracPart[m]], -1]], Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Sin[Add[c, Multiply[d, Power[x, n]]]]]], p]], x]]
```
