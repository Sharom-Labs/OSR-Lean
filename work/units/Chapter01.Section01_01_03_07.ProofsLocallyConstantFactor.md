# Chapter01.Section01_01_03_07.ProofsLocallyConstantFactor: 1.1.3.7 P(x) (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_07/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.1.3.7 #49 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting`. Current proof: `OSR.Rubi.rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]`; `NeQ[b1, 0]`; `NeQ[b2, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.7 #52, `OSR.Rubi.rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsRules044To052OfBinomialByExpansion` (similarity 0.64).
  Reason: The formula holds for all parameters.

```
pattern:    Int[Multiply[Pq_, Power[Add[a1_, Multiply[b1., Power[x_, n.]]], p.], Power[Add[a2_, Multiply[b2., Power[x_, n.]]], p.]], x_symbol]
Rubi tests: {FreeQ[{a1, b1, a2, b2, n, p}, x], PolyQ[Pq, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], Not[And[EqQ[n, 1], LinearQ[Pq, x]]]}
result:     Star[Multiply[Power[Add[a1, Multiply[b1, Power[x, n]]], FracPart[p]], Power[Add[a2, Multiply[b2, Power[x, n]]], FracPart[p]], Power[Power[Add[Multiply[a1, a2], Multiply[b1, b2, Power[x, Multiply[2, n]]]], FracPart[p]], -1]], Int[Multiply[Pq, Power[Add[Multiply[a1, a2], Multiply[b1, b2, Power[x, Multiply[2, n]]]], p]], x]]
```
