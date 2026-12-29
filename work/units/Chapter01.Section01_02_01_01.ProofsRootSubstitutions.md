# Chapter01.Section01_02_01_01.ProofsRootSubstitutions: 1.2.1.1 (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_01/ProofsRootSubstitutions.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 1.2.1.1 #22 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_01Rule022QuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule022QuadraticPowerSubstitution_holds_real`.
- Review: `Or[Not[IntegerQ[p]], GtQ[c, 0]]`; `Or[Not[IntegerQ[p]], GtQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0]]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value where a + b x + c x^2 is negative; at other points the formula also holds there.
- Closest exact range: 1.2.1.1 #18, `OSR.Rubi.rubi01_02_01_01Rule018QuadraticPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsLinearShift` (same family).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[Multiply[4, p]]}
result:     Star[Multiply[4, Sqrt[Power[Add[b, Multiply[2, c, x]], 2]], Power[Add[b, Multiply[2, c, x]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[4, Add[p, 1]], Multiply[-1, 1]]], Power[Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c], Multiply[4, c, Power[x, 4]]]], -1]], x], x, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[4, -1]]]]]
```

### 1.2.1.1 #23 (release), real — make the condition exact (easy)

- Rule: `integration.rubi01_02_01_01Rule023QuadraticPowerSubstitution`. Current proof: `OSR.Rubi.rubi01_02_01_01Rule023QuadraticPowerSubstitution_holds_real`.
- Review: `Or[Not[IntegerQ[p]], GtQ[c, 0]]`; `Or[Not[IntegerQ[p]], GtQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Multiply[4, a, c], Multiply[-1, Power[b, 2]]], 0]]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: For all other parameters the result has no value where a + b x + c x^2 is negative; at other points the formula also holds there.
- Closest exact range: 1.2.1.1 #18, `OSR.Rubi.rubi01_02_01_01Rule018QuadraticPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsLinearShift` (same family).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p_], x_symbol]
Rubi tests: {FreeQ[{a, b, c}, x], IntegerQ[Multiply[3, p]]}
result:     Star[Multiply[3, Sqrt[Power[Add[b, Multiply[2, c, x]], 2]], Power[Add[b, Multiply[2, c, x]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[3, Add[p, 1]], Multiply[-1, 1]]], Power[Sqrt[Add[Power[b, 2], Multiply[-1, 4, a, c], Multiply[4, c, Power[x, 3]]]], -1]], x], x, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]]]]
```
