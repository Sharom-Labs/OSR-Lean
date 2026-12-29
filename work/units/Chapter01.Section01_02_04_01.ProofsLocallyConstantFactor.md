# Chapter01.Section01_02_04_01.ProofsLocallyConstantFactor: 1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_01/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 1.2.4.1 #5 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_04_01Rule005OneOverSqrtOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #94, `OSR.Rubi.rubi01_02_02_04Rule094XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.76).

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]]}
result:     Star[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]]], -1]], Int[Multiply[1, Power[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]]], -1]], x]]
```

### 1.2.4.1 #8 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_01Rule008PowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_04_01Rule008PowerOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #18, `OSR.Rubi.rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.75).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Power[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, p, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]], p], Power[Multiply[Power[x, Multiply[p, q]], Power[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]], p]], -1]], Int[Multiply[Power[x, Multiply[p, q]], Power[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]], p]], x]]
```

### 1.2.4.1 #3 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_04_01Rule003SqrtOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `NeQ[Add[n, Multiply[-1, q]], 0]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #67, `OSR.Rubi.rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValuesByRotation` (similarity 0.73).

```
pattern:    Int[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, n, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]]}
result:     Star[Multiply[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]]], Power[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]]], -1]], Int[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]]], x]]
```
