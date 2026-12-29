# Chapter07.Section07_03_06.ProofsRules052To060OfExpOfArccothAndXPowerBySubstitution: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRules052To060OfExpOfArccothAndXPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

5 open tasks, easiest first.
### 7.3.6 #59 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule059XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.62).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, n}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], IntegerQ[p]}
result:     Star[Multiply[-1, Power[d, p], Power[Multiply[e, x], m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[c, x, Power[d, -1]]], p], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[-1, n, Power[2, -1]]], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #57 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule057LinearPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.57).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[-1, Power[Multiply[1, Power[x, -1]], p], Power[Add[c, Multiply[d, x]], p], Power[Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], -1]], Subst[Int[Multiply[Power[Add[1, Multiply[c, x, Power[d, -1]]], p], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[-1, n, Power[2, -1]]], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #53 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule053XPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.56).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, m, n}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[Multiply[c, x], m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #60 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule060XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.55).

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Add[c_, Multiply[d., x_]], p_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, e, m, n, p}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[-1, Power[Multiply[e, x], m], Power[Multiply[1, Power[x, -1]], Add[m, p]], Power[Add[c, Multiply[d, x]], p], Power[Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], -1]], Subst[Int[Multiply[Power[Add[1, Multiply[c, x, Power[d, -1]]], p], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[-1, n, Power[2, -1]]], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #52 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule052XPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.53).

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[Multiply[c, x], m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
