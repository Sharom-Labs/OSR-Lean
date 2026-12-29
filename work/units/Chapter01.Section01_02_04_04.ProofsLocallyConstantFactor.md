# Chapter01.Section01_02_04_04.ProofsLocallyConstantFactor: 1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p

File: `OSR/Rubi/Chapter01/Section01_02_04_04/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 1.2.4.4 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewriting`. Current proof: `OSR.Rubi.rubi01_02_04_04Rule017XPowerTimesBinomialTimesPowerOfXPowerSumRewriting_holds_complex`.
- Review: `EqQ[q, Add[k, Multiply[-1, j]]]`; `EqQ[n, Add[Multiply[2, k], Multiply[-1, j]]]`; `NeQ[Add[k, Multiply[-1, j]], 0]`; `Or[NeQ[b, 0], NeQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.2.3 #18, `OSR.Rubi.rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues` (similarity 0.74).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m.], Add[A_, Multiply[B., Power[x_, q_]]], Power[Add[Multiply[a., Power[x_, j.]], Multiply[b., Power[x_, k.]], Multiply[c., Power[x_, n.]]], p_]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, A, B, j, k, m, p}, x], EqQ[q, Add[k, Multiply[-1, j]]], EqQ[n, Add[Multiply[2, k], Multiply[-1, j]]], Not[IntegerQ[p]], PosQ[Add[k, Multiply[-1, j]]]}
result:     Star[Multiply[Power[Add[Multiply[a, Power[x, j]], Multiply[b, Power[x, k]], Multiply[c, Power[x, n]]], p], Power[Multiply[Power[x, Multiply[j, p]], Power[Add[a, Multiply[b, Power[x, Add[k, Multiply[-1, j]]]], Multiply[c, Power[x, Multiply[2, Add[k, Multiply[-1, j]]]]]], p]], -1]], Int[Multiply[Power[x, Add[m, Multiply[j, p]]], Add[A, Multiply[B, Power[x, Add[k, Multiply[-1, j]]]]], Power[Add[a, Multiply[b, Power[x, Add[k, Multiply[-1, j]]]], Multiply[c, Power[x, Multiply[2, Add[k, Multiply[-1, j]]]]]], p]], x]]
```
