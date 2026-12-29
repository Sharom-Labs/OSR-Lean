# Chapter01.Section01_02_01_02.ProofsLocallyConstantFactorRules004To041OfQuadraticPowerByRewriting: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsLocallyConstantFactorRules004To041OfQuadraticPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.2 #41 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.73).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, e, m}, x]}
result:     Star[Multiply[Power[Multiply[e, x], m], Power[Add[Multiply[b, x], Multiply[c, Power[x, 2]]], p], Power[Multiply[Power[x, Add[m, p]], Power[Add[b, Multiply[c, x]], p]], -1]], Int[Multiply[Power[x, Add[m, p]], Power[Add[b, Multiply[c, x]], p]], x]]
```

### 1.2.1.2 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #62, `OSR.Rubi.rubi01_02_01_02Rule062OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m.], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[c, IntPart[p]], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, FracPart[p]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Add[Multiply[b, Power[2, -1]], Multiply[c, x]], Multiply[2, p]]], x]]
```
