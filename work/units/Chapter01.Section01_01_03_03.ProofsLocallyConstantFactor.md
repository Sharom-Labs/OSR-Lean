# Chapter01.Section01_01_03_03.ProofsLocallyConstantFactor: 1.1.3.3 (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_03/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.1.3.3 #73 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_03Rule073TwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.3 #43, `OSR.Rubi.rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.61).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n.]]], p.], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p, q}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[q]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[x, Multiply[n, FracPart[q]]], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[d, Multiply[c, Power[x, n]]], FracPart[q]], -1]], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q], Power[Power[x, Multiply[n, q]], -1]], x]]
```

### 1.1.3.3 #57 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.3 #43, `OSR.Rubi.rubi01_01_03_03Rule043CubeRootOfCubicBinomialOverCubicBinomialSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.59).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., Power[x_, n.]]], p_], Power[Add[c_, Multiply[d., Power[x_, mn.]]], q_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p, q}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[q]], Not[IntegerQ[p]]}
result:     Multiply[Power[x, Multiply[n, FracPart[q]]], Power[Add[c, Multiply[d, Power[x, Multiply[-1, n]]]], FracPart[q]], Power[Power[Add[d, Multiply[c, Power[x, n]]], FracPart[q]], -1], Int[Multiply[Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[d, Multiply[c, Power[x, n]]], q], Power[Power[x, Multiply[n, q]], -1]], x]]
```
