# Chapter04.Section04_01_01_01.ProofsRules012To021InClosedForm: 4.1.1.1 (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_01_01/ProofsRules012To021InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.1.1.1 #21 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm`. Current proof: `OSR.Rubi.rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm_holds_complex`.
- Review: `Lean statement's conditions: [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .nint (.app2 .mul (.int 2) (.var "n")), .gt (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Range note: Over ℂ, the condition a > 0 can't be wider: for every other a ≠ 0, (a w)^n = a^n w^n with w = 1 + b sin(c + d x)/a is false in an open set of x, where the arguments of a and w add up to a number outside (-π, π].
- Closest exact range: 4.1.1.1 #29, `OSR.Rubi.rubi04_01_01_01Rule029OneOverLinearInSinSubstitutionWhereCosNonzero_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsHalfAngleTangent` (similarity 0.49).
  Reason: The formula holds exactly for these parameters. e(c, d) and d are in denominators of the new integral's substitution and of the result, so without them the formula has no value.

```
pattern:    Int[Power[Add[a_, Multiply[b., sin[Add[c., Multiply[d., x_]]]]], n_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[Multiply[2, n]]], GtQ[a, 0]}
result:     Multiply[-1, Power[2, Add[n, Multiply[1, Power[2, -1]]]], Power[a, Add[n, Multiply[-1, 1, Power[2, -1]]]], b, Cos[Add[c, Multiply[d, x]]], Power[Multiply[d, Sqrt[Add[a, Multiply[b, Sin[Add[c, Multiply[d, x]]]]]]], -1], Hypergeometric2F1[Multiply[1, Power[2, -1]], Add[Multiply[1, Power[2, -1]], Multiply[-1, n]], Multiply[3, Power[2, -1]], Multiply[1, Power[2, -1], Add[1, Multiply[-1, b, Sin[Add[c, Multiply[d, x]]], Power[a, -1]]]]]]
```
