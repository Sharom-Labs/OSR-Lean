# Chapter01.Section01_01_01_05.ProofsLocallyConstantFactor: 1.1.1.5 P(x) (a+b x)^m (c+d x)^n

File: `OSR/Rubi/Chapter01/Section01_01_01_05/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.1.5 #2 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[b, c], Multiply[a, d]], 0]`; `EqQ[m, n]`; `NeQ[b, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.4 #140, `OSR.Rubi.rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_04.ProofsRules045To153ByExpansion` (similarity 0.69).

```
pattern:    Int[Multiply[Px_, Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, n}, x], PolyQ[Px, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[m, n], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Add[a, Multiply[b, x]], FracPart[m]], Power[Add[c, Multiply[d, x]], FracPart[m]], Power[Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 2]]], FracPart[m]], -1]], Int[Multiply[Px, Power[Add[Multiply[a, c], Multiply[b, d, Power[x, 2]]], m]], x]]
```
