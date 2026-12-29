# Chapter07.Section07_02_04.ProofsRule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction: 7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_04/ProofsRule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.2.4 #9 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[p]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], ILtQ[Multiply[Add[m, 1], Power[2, -1]], 0]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, c, Power[Multiply[-1, d], p], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x]]], Multiply[-1, Star[Multiply[2, e, p, Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Add[a, Multiply[b, Acosh[Multiply[c, x]]]]], x]]]]
```

### 7.2.4 #9 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction`. Current proof: `OSR.Rubi.rubi07_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshReduction_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `IntegerQ[p]`; `NeQ[Add[m, 1], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.4 #12, `OSR.Rubi.rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.78).

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m_], Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Add[a., Multiply[b., Acosh[Multiply[c., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[p, 0], ILtQ[Multiply[Add[m, 1], Power[2, -1]], 0]}
result:     Add[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[d, Multiply[e, Power[x, 2]]], p], Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Power[Multiply[f, Add[m, 1]], -1]], Multiply[-1, Star[Multiply[b, c, Power[Multiply[-1, d], p], Power[Multiply[f, Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 1]], Power[Add[1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]], Power[Add[-1, Multiply[c, x]], Add[p, Multiply[-1, 1, Power[2, -1]]]]], x]]], Multiply[-1, Star[Multiply[2, e, p, Power[Multiply[Power[f, 2], Add[m, 1]], -1]], Int[Multiply[Power[Multiply[f, x], Add[m, 2]], Power[Add[d, Multiply[e, Power[x, 2]]], Add[p, Multiply[-1, 1]]], Add[a, Multiply[b, Acosh[Multiply[c, x]]]]], x]]]]
```
