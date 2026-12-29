# Chapter01.Section01_02_03_05.ProofsPolynomialDegree: 1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_05/ProofsPolynomialDegree.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.3.5 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[c, 0]`; `NeQ[Add[Expon[Pq[Power[x, n]], x], Multiply[2, n, p], 1], 0]`; `IntegerQ[n]`; `GtQ[n, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.69).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[With[{Set[Pqq, Coeff[Pq, x, q]]}, Add[Multiply[Pqq, Power[x, Add[q, Multiply[-1, 2, n], 1]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Add[q, Multiply[2, n, p], 1]], -1]], Int[Multiply[ExpandToSum[Add[Pq, Multiply[-1, Pqq, Power[x, q]], Multiply[-1, Pqq, Add[Multiply[a, Add[q, Multiply[-1, 2, n], 1], Power[x, Add[q, Multiply[-1, 2, n]]]], Multiply[b, Add[q, Multiply[n, Add[p, Multiply[-1, 1]]], 1], Power[x, Add[q, Multiply[-1, n]]]]], Power[Multiply[c, Add[q, Multiply[2, n, p], 1]], -1]]], x], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]], And[And[GeQ[q, Multiply[2, n]], NeQ[Add[q, Multiply[2, n, p], 1], 0]], Or[Or[IntegerQ[Multiply[2, p]], And[EqQ[n, 1], IntegerQ[Multiply[4, p]]]], IntegerQ[Add[p, Multiply[Add[q, 1], Power[Multiply[2, n], -1]]]]]]]]
```

### 1.2.3.5 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_05Rule015PolynomialInXPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[c, 0]`; `NeQ[Add[Expon[Pq[Power[x, n]], x], Multiply[2, n, p], 1], 0]`; `IntegerQ[n]`; `GtQ[n, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.69).

```
pattern:    Int[Multiply[Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[With[{Set[Pqq, Coeff[Pq, x, q]]}, Add[Multiply[Pqq, Power[x, Add[q, Multiply[-1, 2, n], 1]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Add[q, Multiply[2, n, p], 1]], -1]], Int[Multiply[ExpandToSum[Add[Pq, Multiply[-1, Pqq, Power[x, q]], Multiply[-1, Pqq, Add[Multiply[a, Add[q, Multiply[-1, 2, n], 1], Power[x, Add[q, Multiply[-1, 2, n]]]], Multiply[b, Add[q, Multiply[n, Add[p, Multiply[-1, 1]]], 1], Power[x, Add[q, Multiply[-1, n]]]]], Power[Multiply[c, Add[q, Multiply[2, n, p], 1]], -1]]], x], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]], And[And[GeQ[q, Multiply[2, n]], NeQ[Add[q, Multiply[2, n, p], 1], 0]], Or[Or[IntegerQ[Multiply[2, p]], And[EqQ[n, 1], IntegerQ[Multiply[4, p]]]], IntegerQ[Add[p, Multiply[Add[q, 1], Power[Multiply[2, n], -1]]]]]]]]
```
