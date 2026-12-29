# Chapter01.Section01_02_03_02.ProofsLocallyConstantFactor: 1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_02/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.2 #38 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[mn, Multiply[-1, n]]`; `NeQ[n, 0]`; `Or[NeQ[a, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.74).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, mn_]], Multiply[c., Power[x_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, p}, x], EqQ[mn, Multiply[-1, n]], Not[IntegerQ[p]], PosQ[n]}
result:     Star[Multiply[Power[x, Multiply[n, FracPart[p]]], Power[Add[a, Multiply[b, Power[Power[x, n], -1]], Multiply[c, Power[x, n]]], FracPart[p]], Power[Power[Add[b, Multiply[a, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, n, p]]], Power[Add[b, Multiply[a, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.2 #5 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[b, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #66, `OSR.Rubi.rubi01_02_02_04Version4_16Rule066XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules063To066WithPowersOfQuadraticBinomialByExpansion` (similarity 0.7).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n, p}, x], EqQ[n2, Multiply[2, n]], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[Multiply[2, p]]]}
result:     Multiply[Power[a, IntPart[p]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Power[Add[1, Multiply[2, c, Power[x, n], Power[b, -1]]], Multiply[2, FracPart[p]]], -1], Int[Multiply[Power[Multiply[d, x], m], Power[Add[1, Multiply[2, c, Power[x, n], Power[b, -1]]], Multiply[2, p]]], x]]
```
