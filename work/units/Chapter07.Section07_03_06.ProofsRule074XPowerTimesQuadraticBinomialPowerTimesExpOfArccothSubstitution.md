# Chapter07.Section07_03_06.ProofsRule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.3.6 #74 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `IntegerQ[m]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[m], LeQ[3, m, Multiply[-2, Add[p, 1]]], IntegerQ[p]}
result:     Star[Multiply[-1, Power[Multiply[-1, c], p], Power[Power[a, Add[m, 1]], -1]], Subst[Int[Multiply[Power[E, Multiply[n, x]], Power[Coth[x], Add[m, Multiply[2, Add[p, 1]]]], Power[Power[Cosh[x], Multiply[2, Add[p, 1]]], -1]], x], x, Acoth[Multiply[a, x]]]]
```

### 7.3.6 #74 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule074XPowerTimesQuadraticBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `IntegerQ[m]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[m], LeQ[3, m, Multiply[-2, Add[p, 1]]], IntegerQ[p]}
result:     Star[Multiply[-1, Power[Multiply[-1, c], p], Power[Power[a, Add[m, 1]], -1]], Subst[Int[Multiply[Power[E, Multiply[n, x]], Power[Coth[x], Add[m, Multiply[2, Add[p, 1]]]], Power[Power[Cosh[x], Multiply[2, Add[p, 1]]], -1]], x], x, Acoth[Multiply[a, x]]]]
```
