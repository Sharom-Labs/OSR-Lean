# Chapter01.Section01_02_03_06.ProofsPolynomialDegree: 1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_06/ProofsPolynomialDegree.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 1.2.3.6 #12 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, Multiply[n, Add[Multiply[2, p], Expon[Px, x]]], 1], 0]`; `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.7).

```
pattern:    Int[Multiply[Px_, Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Px, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Px, Power[x, n]]]}, Condition[Add[Multiply[Coeff[Px, Power[x, n], q], Power[Multiply[d, x], Add[m, Multiply[n, q], Multiply[-1, 2, n], 1]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Power[d, Add[Multiply[n, q], Multiply[-1, 2, n], 1]], Add[m, Multiply[n, Add[Multiply[2, p], q]], 1]], -1]], Int[Multiply[Power[Multiply[d, x], m], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], ExpandToSum[Add[Px, Multiply[-1, Coeff[Px, Power[x, n], q], Power[x, Multiply[n, q]]], Multiply[-1, Coeff[Px, Power[x, n], q], Add[Multiply[a, Add[m, Multiply[n, q], Multiply[-1, 2, n], 1], Power[x, Multiply[n, Add[q, Multiply[-1, 2]]]]], Multiply[b, Add[m, Multiply[n, Add[p, q, Multiply[-1, 1]]], 1], Power[x, Multiply[n, Add[q, Multiply[-1, 1]]]]]], Power[Multiply[c, Add[m, Multiply[n, Add[Multiply[2, p], q]], 1]], -1]]], x]], x]], And[And[GtQ[q, 1], NeQ[Add[m, Multiply[n, Add[Multiply[2, p], q]], 1], 0]], Or[Or[IntegerQ[Multiply[2, p]], And[EqQ[n, 1], IntegerQ[Multiply[4, p]]]], IntegerQ[Add[p, Multiply[Add[Multiply[n, q], 1], Power[Multiply[2, n], -1]]]]]]]]
```

### 1.2.3.6 #12 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_06Rule012PolynomialInXPowerTimesXPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, Multiply[n, Add[Multiply[2, p], Expon[Px, x]]], 1], 0]`; `IntegerQ[n]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.7 #14, `OSR.Rubi.rubi01_02_01_07Version4_16Rule014QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rules011To014OfQuadraticPowerAndQuadraticBinomialPowerByReduction` (similarity 0.7).

```
pattern:    Int[Multiply[Px_, Power[Multiply[d., x_], m.], Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Px, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Px, Power[x, n]]]}, Condition[Add[Multiply[Coeff[Px, Power[x, n], q], Power[Multiply[d, x], Add[m, Multiply[n, q], Multiply[-1, 2, n], 1]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Power[d, Add[Multiply[n, q], Multiply[-1, 2, n], 1]], Add[m, Multiply[n, Add[Multiply[2, p], q]], 1]], -1]], Int[Multiply[Power[Multiply[d, x], m], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p], ExpandToSum[Add[Px, Multiply[-1, Coeff[Px, Power[x, n], q], Power[x, Multiply[n, q]]], Multiply[-1, Coeff[Px, Power[x, n], q], Add[Multiply[a, Add[m, Multiply[n, q], Multiply[-1, 2, n], 1], Power[x, Multiply[n, Add[q, Multiply[-1, 2]]]]], Multiply[b, Add[m, Multiply[n, Add[p, q, Multiply[-1, 1]]], 1], Power[x, Multiply[n, Add[q, Multiply[-1, 1]]]]]], Power[Multiply[c, Add[m, Multiply[n, Add[Multiply[2, p], q]], 1]], -1]]], x]], x]], And[And[GtQ[q, 1], NeQ[Add[m, Multiply[n, Add[Multiply[2, p], q]], 1], 0]], Or[Or[IntegerQ[Multiply[2, p]], And[EqQ[n, 1], IntegerQ[Multiply[4, p]]]], IntegerQ[Add[p, Multiply[Add[Multiply[n, q], 1], Power[Multiply[2, n], -1]]]]]]]]
```

### 1.2.3.6 #22 (later list), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_real`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, Expon[Pq[Power[x, n]], x], Multiply[2, n, p], 1], 0]`; `IntegerQ[n]`; `GtQ[n, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[With[{Set[Pqq, Coeff[Pq, x, q]]}, Add[Multiply[Pqq, Power[Multiply[d, x], Add[m, q, Multiply[-1, 2, n], 1]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Power[d, Add[q, Multiply[-1, 2, n], 1]], Add[m, q, Multiply[2, n, p], 1]], -1]], Int[Multiply[Power[Multiply[d, x], m], ExpandToSum[Add[Pq, Multiply[-1, Pqq, Power[x, q]], Multiply[-1, Pqq, Add[Multiply[a, Add[m, q, Multiply[-1, 2, n], 1], Power[x, Add[q, Multiply[-1, 2, n]]]], Multiply[b, Add[m, q, Multiply[n, Add[p, Multiply[-1, 1]]], 1], Power[x, Add[q, Multiply[-1, n]]]]], Power[Multiply[c, Add[m, q, Multiply[2, n, p], 1]], -1]]], x], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]], And[And[GeQ[q, Multiply[2, n]], NeQ[Add[m, q, Multiply[2, n, p], 1], 0]], Or[Or[IntegerQ[Multiply[2, p]], And[EqQ[n, 1], IntegerQ[Multiply[4, p]]]], IntegerQ[Add[p, Multiply[Add[q, 1], Power[Multiply[2, n], -1]]]]]]]]
```

### 1.2.3.6 #22 (later list), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction`. Current proof: `OSR.Rubi.rubi01_02_03_06UnreleasedRule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerReduction_holds_complex`.
- Review: `EqQ[n2, Multiply[2, n]]`; `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[Add[m, Expon[Pq[Power[x, n]], x], Multiply[2, n, p], 1], 0]`; `IntegerQ[n]`; `GtQ[n, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Multiply[d., x_], m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, n2_]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, m, p}, x], EqQ[n2, Multiply[2, n]], PolyQ[Pq, Power[x, n]], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], IGtQ[n, 0]}
result:     With[{Set[q, Expon[Pq, x]]}, Condition[With[{Set[Pqq, Coeff[Pq, x, q]]}, Add[Multiply[Pqq, Power[Multiply[d, x], Add[m, q, Multiply[-1, 2, n], 1]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], Add[p, 1]], Power[Multiply[c, Power[d, Add[q, Multiply[-1, 2, n], 1]], Add[m, q, Multiply[2, n, p], 1]], -1]], Int[Multiply[Power[Multiply[d, x], m], ExpandToSum[Add[Pq, Multiply[-1, Pqq, Power[x, q]], Multiply[-1, Pqq, Add[Multiply[a, Add[m, q, Multiply[-1, 2, n], 1], Power[x, Add[q, Multiply[-1, 2, n]]]], Multiply[b, Add[m, q, Multiply[n, Add[p, Multiply[-1, 1]]], 1], Power[x, Add[q, Multiply[-1, n]]]]], Power[Multiply[c, Add[m, q, Multiply[2, n, p], 1]], -1]]], x], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]], And[And[GeQ[q, Multiply[2, n]], NeQ[Add[m, q, Multiply[2, n, p], 1], 0]], Or[Or[IntegerQ[Multiply[2, p]], And[EqQ[n, 1], IntegerQ[Multiply[4, p]]]], IntegerQ[Add[p, Multiply[Add[q, 1], Power[Multiply[2, n], -1]]]]]]]]
```
