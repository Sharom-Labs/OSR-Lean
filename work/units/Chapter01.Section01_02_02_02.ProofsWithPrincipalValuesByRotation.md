# Chapter01.Section01_02_02_02.ProofsWithPrincipalValuesByRotation: 1.2.2.2 (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_02/ProofsWithPrincipalValuesByRotation.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.2 #43 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `Defined[Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #30, `OSR.Rubi.rubi01_02_02_02Rule030XPowerOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.54).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x]}
result:     Star[Multiply[Power[a, IntPart[p]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]], -1]]], FracPart[p]], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]], -1]]], FracPart[p]]], -1]], Int[Multiply[Power[Multiply[d, x], m], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]], -1]]], p], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]]], -1]]], p]], x]]
```

### 1.2.2.2 #20 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `Defined[Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]`; `NeQ[a, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #24, `OSR.Rubi.rubi01_02_02_02UnreleasedRule024XPowerOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x]}
result:     Multiply[Power[a, IntPart[p]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]], -1]]], FracPart[p]], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]], -1]]], FracPart[p]]], -1], Int[Multiply[Power[Multiply[d, x], m], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]], -1]]], p], Power[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c]]]]], -1]]], p]], x]]
```
