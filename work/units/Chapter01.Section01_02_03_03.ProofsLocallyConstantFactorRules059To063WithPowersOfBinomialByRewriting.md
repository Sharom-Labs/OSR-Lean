# Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRules059To063WithPowersOfBinomialByRewriting: 1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_03/ProofsLocallyConstantFactorRules059To063WithPowersOfBinomialByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.3.3 #63 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule063ThreeBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule063ThreeBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.56).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[f_, Multiply[g., Power[x_, n_]]], r.], Power[Add[a_, Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, f, g, n, p, q, r}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[x, n], Power[e, -1]]], FracPart[p]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], Add[p, q]], Power[Add[f, Multiply[g, Power[x, n]]], r], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], Power[x, n]]], p]], x]]
```

### 1.2.3.3 #59 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule059TwoBinomialPowersTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule059TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #21, `OSR.Rubi.rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValues` (similarity 0.55).
  Reason: If n2 ≠ 2 n, the derivative of the result is not the integrand; for the other excluded parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[f_, Multiply[g., Power[x_, n_]]], r.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p, q, r}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, FracPart[p]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[f, Multiply[g, Power[x, n]]], r], Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, p]]], x]]
```

### 1.2.3.3 #62 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[e, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.3.3 #20, `OSR.Rubi.rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_03_03.ProofsWithPrincipalValuesByRotation` (similarity 0.57).

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, n_]]], q.], Power[Add[f_, Multiply[g., Power[x_, n_]]], r.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, g, n, p, q, r}, x], EqQ[n2, Multiply[2, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], FracPart[p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[x, n], Power[e, -1]]], FracPart[p]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, Power[x, n]]], Add[p, q]], Power[Add[f, Multiply[g, Power[x, n]]], r], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], Power[x, n]]], p]], x]]
```
