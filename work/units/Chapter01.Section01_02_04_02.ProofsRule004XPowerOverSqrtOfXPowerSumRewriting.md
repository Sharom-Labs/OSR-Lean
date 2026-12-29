# Chapter01.Section01_02_04_02.ProofsRule004XPowerOverSqrtOfXPowerSumRewriting: 1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_02/ProofsRule004XPowerOverSqrtOfXPowerSumRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.4.2 #4 (release), real — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_real`.
- Review: `NeQ[b, 0]`; `NeQ[n, q]`; `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `Or[Or[IntegerQ[Multiply[q, Power[2, -1]]], Not[IntegerQ[q]]], Or[Not[IntegerQ[m]], Not[IntegerQ[n]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #90, `OSR.Rubi.rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Or[And[And[EqQ[m, 1], EqQ[n, 3]], EqQ[q, 2]], And[And[Or[Or[Or[EqQ[Add[m, Multiply[1, Power[2, -1]]]], EqQ[m, Multiply[3, Power[2, -1]]]], EqQ[m, Multiply[1, Power[2, -1]]]], EqQ[m, Multiply[5, Power[2, -1]]]], EqQ[n, 3]], EqQ[q, 1]]]}
result:     Star[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q, Power[2, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], -1]], x]]
```

### 1.2.4.2 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_complex`.
- Review: `NeQ[b, 0]`; `NeQ[n, q]`; `EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]]`; `Or[Or[IntegerQ[Multiply[q, Power[2, -1]]], Not[IntegerQ[q]]], Or[Not[IntegerQ[m]], Not[IntegerQ[n]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.4 #90, `OSR.Rubi.rubi01_02_02_04UnreleasedRule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWithPrincipalValues` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Sqrt[Add[Multiply[a., Power[x_, q.]], Multiply[b., Power[x_, n.]], Multiply[c., Power[x_, r.]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, m, n, q}, x], EqQ[r, Add[Multiply[2, n], Multiply[-1, q]]], PosQ[Add[n, Multiply[-1, q]]], Or[And[And[EqQ[m, 1], EqQ[n, 3]], EqQ[q, 2]], And[And[Or[Or[Or[EqQ[Add[m, Multiply[1, Power[2, -1]]]], EqQ[m, Multiply[3, Power[2, -1]]]], EqQ[m, Multiply[1, Power[2, -1]]]], EqQ[m, Multiply[5, Power[2, -1]]]], EqQ[n, 3]], EqQ[q, 1]]]}
result:     Star[Multiply[Power[x, Multiply[q, Power[2, -1]]], Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], Power[Sqrt[Add[Multiply[a, Power[x, q]], Multiply[b, Power[x, n]], Multiply[c, Power[x, Add[Multiply[2, n], Multiply[-1, q]]]]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[-1, q, Power[2, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, Add[n, Multiply[-1, q]]]], Multiply[c, Power[x, Multiply[2, Add[n, Multiply[-1, q]]]]]]], -1]], x]]
```
