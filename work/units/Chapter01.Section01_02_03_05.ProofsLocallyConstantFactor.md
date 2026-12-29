# Chapter01.Section01_02_03_05.ProofsLocallyConstantFactor: 1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_05/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.3.5 #4 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Version4_16Rule004PolynomialTimesTrinomialPowerRewriting`. Current proof: `OSR.Rubi.rubi01_02_03_05Version4_16Rule004PolynomialTimesTrinomialPowerRewriting_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #2, `OSR.Rubi.rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, x], EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], Not[IntegerQ[Multiply[2, p]]]}
result:     Multiply[Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], FracPart[p]], Power[Multiply[Power[Multiply[4, c], IntPart[p]], Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, FracPart[p]]]], -1], Int[Multiply[Pq, Power[Add[b, Multiply[2, c, Power[x, n]]], Multiply[2, p]]], x]]
```
