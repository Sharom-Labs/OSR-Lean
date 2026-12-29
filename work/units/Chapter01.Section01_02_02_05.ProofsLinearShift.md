# Chapter01.Section01_02_02_05.ProofsLinearShift: 1.2.2.5 P(x) (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_05/ProofsLinearShift.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.2.5 #9 (later list), real — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_real`.
- Review: `EqQ[Expon[Q4, x], 4]`; `NeQ[Coeff[Q4, x, 4], 0]`; `EqQ[Add[Power[Coeff[Q4, x, 3], 3], Multiply[-1, 4, Coeff[Q4, x, 2], Coeff[Q4, x, 3], Coeff[Q4, x, 4]], Multiply[8, Coeff[Q4, x, 1], Power[Coeff[Q4, x, 4], 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs a polynomial with this degree, and denominators that are not 0.
- Closest exact range: 1.1.3.2 #43, `OSR.Rubi.rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (similarity 0.52).

```
pattern:    Int[Multiply[Pq_, Power[Q4_, p_]], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Pq, x], PolyQ[Q4, x, 4], Not[IGtQ[p, 0]]}
result:     With[{Set[a, Coeff[Q4, x, 0]], Set[b, Coeff[Q4, x, 1]], Set[c, Coeff[Q4, x, 2]], Set[d, Coeff[Q4, x, 3]], Set[e, Coeff[Q4, x, 4]]}, Condition[Subst[Int[SimplifyIntegrand[Multiply[ReplaceAll[Pq, Rule[x, Add[Multiply[-1, d, Power[Multiply[4, e], -1]], x]]], Power[Add[a, Multiply[Power[d, 4], Power[Multiply[256, Power[e, 3]], -1]], Multiply[-1, b, d, Power[Multiply[8, e], -1]], Multiply[Add[c, Multiply[-1, 3, Power[d, 2], Power[Multiply[8, e], -1]]], Power[x, 2]], Multiply[e, Power[x, 4]]], p]], x], x], x, Add[Multiply[d, Power[Multiply[4, e], -1]], x]], And[EqQ[Add[Power[d, 3], Multiply[-1, 4, c, d, e], Multiply[8, b, Power[e, 2]]], 0], NeQ[d, 0]]]]
```

### 1.2.2.5 #9 (later list), complex — make the condition exact (hard)

- Rule: `integration.rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_complex`.
- Review: `EqQ[Expon[Q4, x], 4]`; `NeQ[Coeff[Q4, x, 4], 0]`; `EqQ[Add[Power[Coeff[Q4, x, 3], 3], Multiply[-1, 4, Coeff[Q4, x, 2], Coeff[Q4, x, 3], Coeff[Q4, x, 4]], Multiply[8, Coeff[Q4, x, 1], Power[Coeff[Q4, x, 4], 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: The formula needs a polynomial with this degree, and denominators that are not 0.
- Closest exact range: 1.1.3.2 #43, `OSR.Rubi.rubi01_01_03_02Rule043XPowerOverBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules039To046ByExpansion` (similarity 0.52).

```
pattern:    Int[Multiply[Pq_, Power[Q4_, p_]], x_symbol]
Rubi tests: {FreeQ[p, x], PolyQ[Pq, x], PolyQ[Q4, x, 4], Not[IGtQ[p, 0]]}
result:     With[{Set[a, Coeff[Q4, x, 0]], Set[b, Coeff[Q4, x, 1]], Set[c, Coeff[Q4, x, 2]], Set[d, Coeff[Q4, x, 3]], Set[e, Coeff[Q4, x, 4]]}, Condition[Subst[Int[SimplifyIntegrand[Multiply[ReplaceAll[Pq, Rule[x, Add[Multiply[-1, d, Power[Multiply[4, e], -1]], x]]], Power[Add[a, Multiply[Power[d, 4], Power[Multiply[256, Power[e, 3]], -1]], Multiply[-1, b, d, Power[Multiply[8, e], -1]], Multiply[Add[c, Multiply[-1, 3, Power[d, 2], Power[Multiply[8, e], -1]]], Power[x, 2]], Multiply[e, Power[x, 4]]], p]], x], x], x, Add[Multiply[d, Power[Multiply[4, e], -1]], x]], And[EqQ[Add[Power[d, 3], Multiply[-1, 4, c, d, e], Multiply[8, b, Power[e, 2]]], 0], NeQ[d, 0]]]]
```
