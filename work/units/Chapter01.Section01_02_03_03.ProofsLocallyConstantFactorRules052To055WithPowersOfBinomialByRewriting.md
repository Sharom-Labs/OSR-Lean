# Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRules052To055WithPowersOfBinomialByRewriting: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsLocallyConstantFactorRules052To055WithPowersOfBinomialByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.3 #52 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_03_03Rule052TwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule052TwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[-2, mn]]`; `NeQ[Multiply[-1, mn], 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.54).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, mn.]]], q_], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, mn, p, q}, x], EqQ[n2, Multiply[-2, mn]], Not[IntegerQ[p]], Not[IntegerQ[q]], PosQ[n2]}
result:     Star[Multiply[Power[e, IntPart[q]], Power[x, Multiply[-1, mn, FracPart[q]]], Power[Add[d, Multiply[e, Power[x, mn]]], FracPart[q]], Power[Power[Add[1, Multiply[d, Power[x, Multiply[-1, mn]], Power[e, -1]]], FracPart[q]], -1]], Int[Multiply[Power[x, Multiply[mn, q]], Power[Add[1, Multiply[d, Power[x, Multiply[-1, mn]], Power[e, -1]]], q], Power[Add[a, Multiply[c, Power[x, n2]]], p]], x]]
```

### 1.2.3.3 #55 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `EqQ[mn2, Multiply[2, mn]]`; `NeQ[n, 0]`; `Or[NeQ[b, 0], NeQ[a, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.5).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n.]]], q.], Power[Add[a., Multiply[b., Power[x_, mn.]], Multiply[c., Power[x_, mn2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p, q}, x], EqQ[mn, Multiply[-1, n]], EqQ[mn2, Multiply[2, mn]], Not[IntegerQ[p]], Not[IntegerQ[q]], PosQ[n]}
result:     Star[Multiply[Power[x, Multiply[2, n, FracPart[p]]], Power[Add[a, Multiply[b, Power[x, Multiply[-1, n]]], Multiply[c, Power[x, Multiply[-2, n]]]], FracPart[p]], Power[Power[Add[c, Multiply[b, Power[x, n]], Multiply[a, Power[x, Multiply[2, n]]]], FracPart[p]], -1]], Int[Multiply[Power[x, Multiply[-2, n, p]], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[c, Multiply[b, Power[x, n]], Multiply[a, Power[x, Multiply[2, n]]]], p]], x]]
```
