# Chapter01.Section01_02_01_06Version4_16.ProofsLocallyConstantFactor: 1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q

File: `OSR/Rubi/Chapter01/Section01_02_01_06Version4_16/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.6 #3 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_06Version4_16Rule003LinearPowerTimesTwoQuadraticPowersRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_06Version4_16Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #71, `OSR.Rubi.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.76).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], m.], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_], Multiply[f., Power[x_, 2]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, h, m, p, q}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, x]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Power[Add[g, Multiply[h, x]], m], Power[Add[b, Multiply[2, c, x]], Multiply[2, p]], Power[Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]], q]], x]]
```

### 1.2.1.6 #4 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_06Version4_16Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_06Version4_16Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #71, `OSR.Rubi.rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], m.], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[f., Power[x_, 2]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, f, g, h, m, p, q}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, x]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Power[Add[g, Multiply[h, x]], m], Power[Add[b, Multiply[2, c, x]], Multiply[2, p]], Power[Add[d, Multiply[f, Power[x, 2]]], q]], x]]
```
