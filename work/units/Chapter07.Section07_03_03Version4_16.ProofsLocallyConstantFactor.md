# Chapter07.Section07_03_03Version4_16.ProofsLocallyConstantFactor: 7.3.3 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_03Version4_16/ProofsLocallyConstantFactor.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

3 open tasks, easiest first.
### 7.3.3 #38 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `NeQ[c, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[c, Power[x, 2], Power[d, -1]]], p], -1], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[1, Multiply[c, Power[x, 2], Power[d, -1]]], p], Power[E, Multiply[n, Atanh[Multiply[a, x]]]]], x]]
```

### 7.3.3 #37 (4.16.1), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], Not[GtQ[c, 0]]}
result:     Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], p], Power[Add[1, Multiply[a, x]], p]], -1], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[1, Multiply[-1, a, x]], p], Power[Add[1, Multiply[a, x]], p], Power[E, Multiply[n, Atanh[Multiply[a, x]]]]], x]]
```

### 7.3.3 #54 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0]`; `NeQ[d, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.61).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., x_]], p_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Not[IntegerQ[p]]}
result:     Multiply[Power[Add[c, Multiply[d, x]], p], Power[Multiply[Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p]], -1], Int[Multiply[u, Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]]], x]]
```
