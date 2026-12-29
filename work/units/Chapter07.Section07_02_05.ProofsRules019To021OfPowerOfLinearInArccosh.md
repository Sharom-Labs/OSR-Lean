# Chapter07.Section07_02_05.ProofsRules019To021OfPowerOfLinearInArccosh: 7.2.5 u (a+b arccosh(c x))^n

File: `OSR/Rubi/Chapter07/Section07_02_05/ProofsRules019To021OfPowerOfLinearInArccosh.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.2.5 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction`. Current proof: `OSR.Rubi.rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0), .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0), .int (.var "m"), .gt (.var "m") (.int 0), .gt (.var "d1") (.int 0), .gt (.int 0) (.var "d2"), .gt (.int (-1)) (.var "n"), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e1") (.int 0), .ne (.var "e2") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the conditions d1 > 0 and d2 < 0 follow where the integrand has a value, because ArcCosh needs c x ≥ 1. Over ℂ they can't be weaker: the integrand contains √(d1 (1 + c x)) and √(-d2 (c x - 1)), and the result needs √(-d1 d2) √(c x + 1) √(c x - 1) in their place. For d1 or -d2 not positive, the first root changes its sign on a ray from c x = -1, and the second on a ray from c x = 1, which are not the cuts of √(c x + 1) √(c x - 1); so the signs differ on an open set of x.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_], Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IGtQ[m, 0], GtQ[d1, 0], LtQ[d2, 0], LtQ[n, -1]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[Multiply[-1, d1, d2]], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[Multiply[-1, d1, d2]], Add[n, 1]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```

### 7.2.5 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction`. Current proof: `OSR.Rubi.rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0), .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0), .int (.var "m"), .gt (.var "m") (.int 0), .gt (.var "d1") (.int 0), .gt (.int 0) (.var "d2"), .gt (.int (-1)) (.var "n"), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "e1") (.int 0), .ne (.var "e2") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℝ the conditions d1 > 0 and d2 < 0 follow where the integrand has a value, because ArcCosh needs c x ≥ 1. Over ℂ they can't be weaker: the integrand contains √(d1 (1 + c x)) and √(-d2 (c x - 1)), and the result needs √(-d1 d2) √(c x + 1) √(c x - 1) in their place. For d1 or -d2 not positive, the first root changes its sign on a ray from c x = -1, and the second on a ray from c x = 1, which are not the cuts of √(c x + 1) √(c x - 1); so the signs differ on an open set of x.
- Closest exact range: 2.3 #40, `OSR.Rubi.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution_holds_complex` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules017To109BySubstitution` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[f_, Multiply[g., x_]], m.], Power[Add[a., Multiply[b., Acosh[Multiply[c., x_]]]], n_], Power[Multiply[Sqrt[Add[d1_, Multiply[e1., x_]]], Sqrt[Add[d2_, Multiply[e2., x_]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d1, e1, d2, e2, f, g}, x], EqQ[Add[e1, Multiply[-1, c, d1]], 0], EqQ[Add[e2, Multiply[c, d2]], 0], IGtQ[m, 0], GtQ[d1, 0], LtQ[d2, 0], LtQ[n, -1]}
result:     Add[Multiply[Power[Add[f, Multiply[g, x]], m], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]], Power[Multiply[b, c, Sqrt[Multiply[-1, d1, d2]], Add[n, 1]], -1]], Multiply[-1, Star[Multiply[g, m, Power[Multiply[b, c, Sqrt[Multiply[-1, d1, d2]], Add[n, 1]], -1]], Int[Multiply[Power[Add[f, Multiply[g, x]], Add[m, Multiply[-1, 1]]], Power[Add[a, Multiply[b, Acosh[Multiply[c, x]]]], Add[n, 1]]], x]]]]
```
