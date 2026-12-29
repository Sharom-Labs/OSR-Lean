# Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRules010To051OfBinomialPowerByRewriting: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsLocallyConstantFactorRules010To051OfBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.3 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.56).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, e, n, p, q}, x], EqQ[n2, Multiply[2, n]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[x, Multiply[n, FracPart[p]]], Power[Add[b, Multiply[c, Power[x, n]]], FracPart[p]]], -1]], Int[Multiply[Power[x, Multiply[n, p]], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[b, Multiply[c, Power[x, n]]], p]], x]]
```

### 1.2.3.3 #51 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.51).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, mn.]]], q_], Power[Add[a., Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n, p, q}, x], EqQ[n2, Multiply[2, n]], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[p]], Not[IntegerQ[q]], PosQ[n]}
result:     Star[Multiply[Power[e, IntPart[q]], Power[x, Multiply[n, FracPart[q]]], Power[Add[d, Multiply[e, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[1, Multiply[d, Power[x, n], Power[e, -1]]], FracPart[q]], -1]], Int[Multiply[Power[x, Multiply[-1, n, q]], Power[Add[1, Multiply[d, Power[x, n], Power[e, -1]]], q], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```
