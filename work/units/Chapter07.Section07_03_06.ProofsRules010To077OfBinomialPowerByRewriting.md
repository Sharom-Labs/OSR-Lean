# Chapter07.Section07_03_06.ProofsRules010To077OfBinomialPowerByRewriting: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRules010To077OfBinomialPowerByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.3.6 #37 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Power[c, p], Int[Multiply[u, Power[Add[1, Multiply[-1, 1, Power[Multiply[a, x], -1]]], p], Power[Add[1, Multiply[1, Power[Multiply[a, x], -1]]], p], Power[E, Multiply[n, Atanh[Multiply[a, x]]]]], x]]
```

### 7.3.6 #37 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Power[c, p], Int[Multiply[u, Power[Add[1, Multiply[-1, 1, Power[Multiply[a, x], -1]]], p], Power[Add[1, Multiply[1, Power[Multiply[a, x], -1]]], p], Power[E, Multiply[n, Atanh[Multiply[a, x]]]]], x]]
```

### 7.3.6 #10 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `IntegerQ[Multiply[n, Power[2, -1]]]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Multiply[Power[-1, Multiply[n, Power[2, -1]]], Power[c, p]], Int[Multiply[u, Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[Add[1, Multiply[1, Power[Multiply[a, x], -1]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, 1, Power[Multiply[a, x], -1]]], Multiply[n, Power[2, -1]]], -1]], x]]
```

### 7.3.6 #10 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `IntegerQ[Multiply[n, Power[2, -1]]]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (same family).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Multiply[Power[-1, Multiply[n, Power[2, -1]]], Power[c, p]], Int[Multiply[u, Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[Add[1, Multiply[1, Power[Multiply[a, x], -1]]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, 1, Power[Multiply[a, x], -1]]], Multiply[n, Power[2, -1]]], -1]], x]]
```

### 7.3.6 #75 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[p]}
result:     Star[Power[d, p], Int[Multiply[u, Power[x, Multiply[2, p]], Power[Add[1, Multiply[-1, 1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]]], x]]
```

### 7.3.6 #75 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[p]}
result:     Star[Power[d, p], Int[Multiply[u, Power[x, Multiply[2, p]], Power[Add[1, Multiply[-1, 1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]]], x]]
```

### 7.3.6 #77 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_real`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `IntegerQ[Multiply[2, p]]`; `IntegerQ[Add[p, Multiply[n, Power[2, -1]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]}
result:     Star[Multiply[Power[c, p], Power[Power[a, Multiply[2, p]], -1]], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[-1, Multiply[a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```

### 7.3.6 #77 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `IntegerQ[Multiply[2, p]]`; `IntegerQ[Add[p, Multiply[n, Power[2, -1]]]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]}
result:     Star[Multiply[Power[c, p], Power[Power[a, Multiply[2, p]], -1]], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[-1, Multiply[a, x]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[a, x]], Add[p, Multiply[n, Power[2, -1]]]]], x]]
```
