# Chapter01.Section01_02_02_03.ProofsLocallyConstantFactorVersion4_16Rules005To009OfQuadraticBinomialPowerAndQuarticTrinomialPowerByRewriting: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsLocallyConstantFactorVersion4_16Rules005To009OfQuadraticBinomialPowerAndQuarticTrinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.2.3 #9 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #18, `OSR.Rubi.rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.64).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q_], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[x, 2], Power[e, -1]]], FracPart[p]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, q]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], Power[x, 2]]], p]], x]]
```

### 1.2.2.3 #5 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]`; `NeQ[c, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #14, `OSR.Rubi.rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.61).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], p], Power[Power[Add[d, Multiply[e, Power[x, 2]]], Multiply[2, p]], -1], Int[Power[Add[d, Multiply[e, Power[x, 2]]], Add[q, Multiply[2, p]]], x]]
```

### 1.2.2.3 #6 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #49, `OSR.Rubi.rubi01_02_02_03Rule049QuadraticBinomialOverSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.6).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], q.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, p, q}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, 2]]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], q], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, Power[x, 2]]], Multiply[2, p]]], x]]
```
