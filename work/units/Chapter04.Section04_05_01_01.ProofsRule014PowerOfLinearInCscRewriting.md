# Chapter04.Section04_05_01_01.ProofsRule014PowerOfLinearInCscRewriting: 4.5.1.1 (a+b sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_01_01/ProofsRule014PowerOfLinearInCscRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 4.5.1.1 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi04_05_01_01Rule014PowerOfLinearInCscRewritingNondegenerate`. Current proof: `OSR.Rubi.rubi04_05_01_01Rule014PowerOfLinearInCscRewritingNondegenerate_holds_real`.
- Review: `Or[IntegerQ[n], GtQ[a, 0]]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.1 #18, `OSR.Rubi.rubi01_02_01_01Rule018QuadraticPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_01.ProofsLinearShift` (similarity 0.65).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Power[Add[a_, Multiply[b., csc[Add[c., Multiply[d., x_]]]]], n_], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[Multiply[2, n]]], Not[GtQ[a, 0]]}
result:     Star[Multiply[Power[a, IntPart[n]], Power[Add[a, Multiply[b, Csc[Add[c, Multiply[d, x]]]]], FracPart[n]], Power[Power[Add[1, Multiply[b, Power[a, -1], Csc[Add[c, Multiply[d, x]]]]], FracPart[n]], -1]], Int[Power[Add[1, Multiply[b, Power[a, -1], Csc[Add[c, Multiply[d, x]]]]], n], x]]
```
