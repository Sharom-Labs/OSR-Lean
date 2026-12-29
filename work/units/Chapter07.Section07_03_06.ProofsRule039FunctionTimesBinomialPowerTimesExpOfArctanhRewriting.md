# Chapter07.Section07_03_06.ProofsRule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

1 open tasks, easiest first.
### 7.3.6 #39 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule039FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], Not[GtQ[c, 0]]}
result:     Star[Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], p], -1]], Int[Multiply[u, Power[Add[1, Multiply[a, x]], n], Power[Multiply[Power[x, Multiply[2, p]], Power[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]], Add[Multiply[n, Power[2, -1]], Multiply[-1, p]]]], -1]], x]]
```
