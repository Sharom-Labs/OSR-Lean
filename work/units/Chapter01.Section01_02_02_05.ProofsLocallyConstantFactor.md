# Chapter01.Section01_02_02_05.ProofsLocallyConstantFactor: 1.2.2.5 P(x) (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_05/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.2.5 #4 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_02_05Version4_16Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_02_05Version4_16Rule004PolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.67).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], PolyQ[Pq, Power[x, 2]], Greater[Expon[Pq, Power[x, 2]], 1], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, Power[x, 2]]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Pq, Power[Add[b, Multiply[2, c, Power[x, 2]]], Multiply[2, p]]], x]]
```
