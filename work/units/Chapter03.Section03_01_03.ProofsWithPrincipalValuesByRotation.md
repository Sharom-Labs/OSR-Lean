# Chapter03.Section03_01_03.ProofsWithPrincipalValuesByRotation: 3.1.3 (d+e x^r)^q (a+b log(c x^n))^p

File: `OSR/Rubi/Chapter03/Section03_01_03/ProofsWithPrincipalValuesByRotation.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 3.1.3 #16 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_real`.
- Review: `GtQ[d, 0]`; `Defined[Rt[Multiply[-1, e], 2]]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], GtQ[d, 0], NegQ[e]}
result:     Add[Multiply[Asin[Multiply[Rt[Multiply[-1, e], 2], x, Power[Sqrt[d], -1]]], Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Power[Rt[Multiply[-1, e], 2], -1]], Multiply[-1, Star[Multiply[b, n, Power[Rt[Multiply[-1, e], 2], -1]], Int[Multiply[Asin[Multiply[Rt[Multiply[-1, e], 2], x, Power[Sqrt[d], -1]]], Power[x, -1]], x]]]]
```

### 3.1.3 #16 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `GtQ[d, 0]`; `Defined[Rt[Multiply[-1, e], 2]]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], GtQ[d, 0], NegQ[e]}
result:     Add[Multiply[Asin[Multiply[Rt[Multiply[-1, e], 2], x, Power[Sqrt[d], -1]]], Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Power[Rt[Multiply[-1, e], 2], -1]], Multiply[-1, Star[Multiply[b, n, Power[Rt[Multiply[-1, e], 2], -1]], Int[Multiply[Asin[Multiply[Rt[Multiply[-1, e], 2], x, Power[Sqrt[d], -1]]], Power[x, -1]], x]]]]
```

### 3.1.3 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_real`.
- Review: `GtQ[d, 0]`; `Defined[Rt[e, 2]]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], GtQ[d, 0], PosQ[e]}
result:     Add[Multiply[Asinh[Multiply[Rt[e, 2], x, Power[Sqrt[d], -1]]], Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Power[Rt[e, 2], -1]], Multiply[-1, Star[Multiply[b, n, Power[Rt[e, 2], -1]], Int[Multiply[Asinh[Multiply[Rt[e, 2], x, Power[Sqrt[d], -1]]], Power[x, -1]], x]]]]
```

### 3.1.3 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction`. Current proof: `OSR.Rubi.rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_complex`.
- Review: `GtQ[d, 0]`; `Defined[Rt[e, 2]]`; `NeQ[e, 0]`; `NeQ[c, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #54, `OSR.Rubi.rubi01_02_01_02Rule054SqrtLinearOverQuadraticSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsSubstitutions` (similarity 0.67).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[x_, n.]]]]], Power[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], GtQ[d, 0], PosQ[e]}
result:     Add[Multiply[Asinh[Multiply[Rt[e, 2], x, Power[Sqrt[d], -1]]], Add[a, Multiply[b, Log[Multiply[c, Power[x, n]]]]], Power[Rt[e, 2], -1]], Multiply[-1, Star[Multiply[b, n, Power[Rt[e, 2], -1]], Int[Multiply[Asinh[Multiply[Rt[e, 2], x, Power[Sqrt[d], -1]]], Power[x, -1]], x]]]]
```
