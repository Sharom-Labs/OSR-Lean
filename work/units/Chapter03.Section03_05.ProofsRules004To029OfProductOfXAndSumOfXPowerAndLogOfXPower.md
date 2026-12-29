# Chapter03.Section03_05.ProofsRules004To029OfProductOfXAndSumOfXPowerAndLogOfXPower: 3.5 Miscellaneous logarithms

File: `OSR/Rubi/Chapter03/Section03_05/ProofsRules004To029OfProductOfXAndSumOfXPowerAndLogOfXPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

7 open tasks, easiest first.
### 3.5 #21 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction`. Current proof: `OSR.Rubi.rubi03_05Rule021PowerOfLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_complex`.
- Review: `EqQ[r, Add[q, -1]]`; `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[q, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.79).

```
pattern:    Int[Multiply[Power[Log[Multiply[c., Power[x_, n.]]], r.], Power[Multiply[x_, Add[Multiply[a., Power[x_, m.]], Multiply[b., Power[Log[Multiply[c., Power[x_, n.]]], q_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, q, r}, x], EqQ[r, Add[q, Multiply[-1, 1]]]}
result:     Add[Multiply[Log[Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], Power[Multiply[b, n, q], -1]], Multiply[-1, Star[Multiply[a, m, Power[Multiply[b, n, q], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 1]]], Power[Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]], -1]], x]]]]
```

### 3.5 #26 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction`. Current proof: `OSR.Rubi.rubi03_05Rule026SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_complex`.
- Review: `EqQ[r, Add[q, -1]]`; `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[q, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.74).

```
pattern:    Int[Multiply[Add[Multiply[d., Power[x_, m.]], Multiply[e., Power[Log[Multiply[c., Power[x_, n.]]], r.]]], Power[Multiply[x_, Add[Multiply[a., Power[x_, m.]], Multiply[b., Power[Log[Multiply[c., Power[x_, n.]]], q_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, q, r}, x], EqQ[r, Add[q, Multiply[-1, 1]]], NeQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0]}
result:     Add[Multiply[e, Log[Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], Power[Multiply[b, n, q], -1]], Multiply[-1, Star[Multiply[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], Power[Multiply[b, n, q], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, 1]]], Power[Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]], -1]], x]]]]
```

### 3.5 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm`. Current proof: `OSR.Rubi.rubi03_05Rule004LinearInLogOfPowerOfLogOfXPowerOverXClosedForm_holds_complex`.
- Review: `NeQ[c, 0]`; `NeQ[d, 0]`; `NeQ[n, 0]`; `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #94, `OSR.Rubi.rubi02_03Rule094LogOfBinomialInExpSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Add[a., Multiply[b., Log[Multiply[c., Power[Log[Multiply[d., Power[x_, n.]]], p.]]]]], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n, p}, x]}
result:     Add[Multiply[Log[Multiply[d, Power[x, n]]], Add[a, Multiply[b, Log[Multiply[c, Power[Log[Multiply[d, Power[x, n]]], p]]]]], Power[n, -1]], Multiply[-1, b, p, Log[x]]]
```

### 3.5 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction`. Current proof: `OSR.Rubi.rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_complex`.
- Review: `EqQ[r, Add[q, -1]]`; `EqQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0]`; `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[q, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #85, `OSR.Rubi.rubi02_03Rule085LinearPowerTimesExpOfQuadraticBinomialInLogOfLinearPowerSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[Add[u_, Multiply[d., Power[x_, m.]], Multiply[e., Power[Log[Multiply[c., Power[x_, n.]]], r.]]], Power[Multiply[x_, Add[Multiply[a., Power[x_, m.]], Multiply[b., Power[Log[Multiply[c., Power[x_, n.]]], q_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, q, r}, x], EqQ[r, Add[q, Multiply[-1, 1]]], EqQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0]}
result:     Add[Multiply[e, Log[Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], Power[Multiply[b, n, q], -1]], Int[Multiply[u, Power[Multiply[x, Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], -1]], x]]
```

### 3.5 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm`. Current proof: `OSR.Rubi.rubi03_05Rule024SumOfXPowerAndLogOfXPowerOverProductOfXAndSumOfXPowerAndLogOfXPowerClosedForm_holds_complex`.
- Review: `EqQ[r, Add[q, -1]]`; `EqQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0]`; `NeQ[b, 0]`; `NeQ[n, 0]`; `NeQ[q, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #6, `OSR.Rubi.rubi02_03Version4_16Rule006ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.67).
  Reason: It can also hold where RUBI's equations do not, if some parameters are 0.

```
pattern:    Int[Multiply[Add[Multiply[d., Power[x_, m.]], Multiply[e., Power[Log[Multiply[c., Power[x_, n.]]], r.]]], Power[Multiply[x_, Add[Multiply[a., Power[x_, m.]], Multiply[b., Power[Log[Multiply[c., Power[x_, n.]]], q_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, m, n, q, r}, x], EqQ[r, Add[q, Multiply[-1, 1]]], EqQ[Add[Multiply[a, e, m], Multiply[-1, b, d, n, q]], 0]}
result:     Multiply[e, Log[Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], Power[Multiply[b, n, q], -1]]
```

### 3.5 #29 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm`. Current proof: `OSR.Rubi.rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[e, n], Multiply[d, m]], 0]`; `EqQ[Add[Multiply[a, f], Multiply[b, d, Add[q, Multiply[-1, 1]]]], 0]`; `NeQ[a, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #7, `OSR.Rubi.rubi02_03Version4_16Rule007XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.61).
  Reason: It can also hold where RUBI's equations do not, if some parameters are 0.

```
pattern:    Int[Multiply[Add[Multiply[d., Power[x_, m.]], Multiply[e., Power[x_, m.], Log[Multiply[c., Power[x_, n.]]]], Multiply[f., Power[Log[Multiply[c., Power[x_, n.]]], q.]]], Power[Multiply[x_, Power[Add[Multiply[a., Power[x_, m.]], Multiply[b., Power[Log[Multiply[c., Power[x_, n.]]], q_]]], 2]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, q}, x], EqQ[Add[Multiply[e, n], Multiply[d, m]], 0], EqQ[Add[Multiply[a, f], Multiply[b, d, Add[q, Multiply[-1, 1]]]], 0]}
result:     Multiply[d, Log[Multiply[c, Power[x, n]]], Power[Multiply[a, n, Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], -1]]
```

### 3.5 #29 (release), real — make the condition exact (hard)

- Rule: `integration.rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm`. Current proof: `OSR.Rubi.rubi03_05Rule029SumOfXPowerAndXOverProductOfXAndSquareOfSumOfXPowerAndLogOfXPowerClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[e, n], Multiply[d, m]], 0]`; `EqQ[Add[Multiply[a, f], Multiply[b, d, Add[q, Multiply[-1, 1]]]], 0]`; `NeQ[a, 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 3.5 #10, `OSR.Rubi.rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts_holds_real` in `OSR.Rubi.Chapter03.Section03_05.ProofsRules006To010OfPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialByReduction` (similarity 0.32).

```
pattern:    Int[Multiply[Add[Multiply[d., Power[x_, m.]], Multiply[e., Power[x_, m.], Log[Multiply[c., Power[x_, n.]]]], Multiply[f., Power[Log[Multiply[c., Power[x_, n.]]], q.]]], Power[Multiply[x_, Power[Add[Multiply[a., Power[x_, m.]], Multiply[b., Power[Log[Multiply[c., Power[x_, n.]]], q_]]], 2]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f, m, n, q}, x], EqQ[Add[Multiply[e, n], Multiply[d, m]], 0], EqQ[Add[Multiply[a, f], Multiply[b, d, Add[q, Multiply[-1, 1]]]], 0]}
result:     Multiply[d, Log[Multiply[c, Power[x, n]]], Power[Multiply[a, n, Add[Multiply[a, Power[x, m]], Multiply[b, Power[Log[Multiply[c, Power[x, n]]], q]]]], -1]]
```
