# Chapter01.Section01_02_02_02.ProofsLocallyConstantFactor: 1.2.2.2 (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_02/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.2 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_02Rule013XPowerTimesQuarticPowerRewriting_holds_complex`.
- Review: `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m_], Power[Add[Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{b, c, d, m, p}, x], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], p], Power[Multiply[Power[Multiply[d, x], Multiply[2, p]], Power[Add[b, Multiply[c, Power[x, 2]]], p]], -1]], Int[Multiply[Power[Multiply[d, x], Add[m, Multiply[2, p]]], Power[Add[b, Multiply[c, Power[x, 2]]], p]], x]]
```

### 1.2.2.2 #7 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.2 #29, `OSR.Rubi.rubi01_02_02_02Rule029XSquaredOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsWithPrincipalValues` (similarity 0.66).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[Multiply[2, p]]]}
result:     Multiply[Power[a, IntPart[p]], Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Power[Add[1, Multiply[2, c, Power[x, 2], Power[b, -1]]], Multiply[2, FracPart[p]]], -1], Int[Multiply[Power[Multiply[d, x], m], Power[Add[1, Multiply[2, c, Power[x, 2], Power[b, -1]]], Multiply[2, p]]], x]]
```
