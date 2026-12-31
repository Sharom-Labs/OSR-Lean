# Chapter01.Section01_02_03_02.ProofsPrincipalWeightedNormalizedTrinomial: 1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_02/ProofsPrincipalWeightedNormalizedTrinomial.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.3.2 #36 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule036XPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `Defined[Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]`; `NeQ[a, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.9 #39, `OSR.Rubi.rubi01_01_02_09Rule039TwoLinearsTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRules026To050OfQuadraticBinomialPowerAndLinearPowerByReduction` (similarity 0.63).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x], EqQ[n2, Multiply[2, n]]}
result:     Star[Multiply[Power[a, IntPart[p]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[Add[1, Multiply[2, c, Power[x, n], Power[Add[b, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]], -1]]], FracPart[p]], Power[Add[1, Multiply[2, c, Power[x, n], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]], -1]]], FracPart[p]]], -1]], Int[Multiply[Power[Multiply[d, x], m], Power[Add[1, Multiply[2, c, Power[x, n], Power[Add[b, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]], -1]]], p], Power[Add[1, Multiply[2, c, Power[x, n], Power[Add[b, Multiply[-1, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]]], -1]]], p]], x]]
```
