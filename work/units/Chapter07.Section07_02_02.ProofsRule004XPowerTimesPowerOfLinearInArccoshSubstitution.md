# Chapter07.Section07_02_02.ProofsRule004XPowerTimesPowerOfLinearInArccoshSubstitution: 7.2.2 (d x)^m (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_02/ProofsRule004XPowerTimesPowerOfLinearInArccoshSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.2.2 #4 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_real`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.2 #4, `OSR.Rubi.rubi07_01_02Rule004XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_02.ProofsRule004XPowerTimesPowerOfLinearInArcsinhSubstitution` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[Power[x, m], Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]]
```

### 7.2.2 #4 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution`. Current proof: `OSR.Rubi.rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution_holds_complex`.
- Review: `Or[IntegerQ[m], GtQ[c, 0]]`; `NeQ[Add[n, 1], 0]`; `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #78, `OSR.Rubi.rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules075To078WithPowersOfXAndLinearAndQuadraticBinomial` (similarity 0.69).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IGtQ[m, 0], GeQ[n, -2], LtQ[n, -1]}
result:     Add[Multiply[Power[x, m], Sqrt[Add[1, Multiply[c, x]]], Sqrt[Add[-1, Multiply[c, x]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Add[n, 1]], -1]], Star[Multiply[1, Power[Multiply[Power[b, 2], Power[c, Add[m, 1]], Add[n, 1]], -1]], Subst[Int[ExpandTrigReduce[Power[x, Add[n, 1]], Multiply[Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[m, Multiply[-1, 1]]], Add[m, Multiply[-1, Add[m, 1], Power[Cosh[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], 2]]]], x], x], x, Add[a, Multiply[b, Acosh[Multiply[c, x]]]]]]]
```
