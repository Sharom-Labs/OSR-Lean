# Chapter07.Section07_05_02.ProofsRules021To032ByExpansion: 7.5.2 Miscellaneous inverse hyperbolic secant

File: `OSR/Rubi/Chapter07/Section07_05_02/ProofsRules021To032ByExpansion.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.5.2 #27 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne`. Current proof: `OSR.Rubi.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne_holds_complex`.
- Review: `IntegerQ[n]`; `NeQ[u, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #24, `OSR.Rubi.rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.69).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n., Asech[u_]]]], x_symbol]
Rubi tests: {FreeQ[m, x], IntegerQ[n]}
result:     Int[Multiply[Power[x, m], Power[Add[Multiply[1, Power[u, -1]], Sqrt[Multiply[Add[1, Multiply[-1, u]], Power[Add[1, u], -1]]], Multiply[1, Power[u, -1], Sqrt[Multiply[Add[1, Multiply[-1, u]], Power[Add[1, u], -1]]]]], n]], x]
```

### 7.5.2 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne`. Current proof: `OSR.Rubi.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne_holds_complex`.
- Review: `IntegerQ[n]`; `NeQ[u, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.5.2 #19, `OSR.Rubi.rubi07_05_02Rule019ExpOfArcsechReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_05_02.ProofsRules001To025OfExpOfArcsechOfXPowerByReduction` (similarity 0.67).

```
pattern:    Int[Power[E, Multiply[n., Asech[u_]]], x_symbol]
Rubi tests: {IntegerQ[n]}
result:     Int[Power[Add[Multiply[1, Power[u, -1]], Sqrt[Multiply[Add[1, Multiply[-1, u]], Power[Add[1, u], -1]]], Multiply[1, Power[u, -1], Sqrt[Multiply[Add[1, Multiply[-1, u]], Power[Add[1, u], -1]]]]], n], x]
```
