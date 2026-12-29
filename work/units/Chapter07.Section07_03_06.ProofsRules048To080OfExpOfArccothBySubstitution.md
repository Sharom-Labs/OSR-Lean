# Chapter07.Section07_03_06.ProofsRules048To080OfExpOfArccothBySubstitution: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRules048To080OfExpOfArccothBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

30 open tasks, easiest first.
### 7.3.6 #62 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #62 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.75).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #78 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, x, Power[a, -1]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[x, Power[a, -1]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #78 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.72).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, x, Power[a, -1]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[x, Power[a, -1]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #64 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #64 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #79 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, x, Power[a, -1]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[x, Power[a, -1]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #79 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]], IntegerQ[m]}
result:     Star[Multiply[-1, Power[c, p]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, x, Power[a, -1]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[x, Power[a, -1]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #61 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[Multiply[2, p]]}
result:     Star[Multiply[-1, Power[c, n]], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #61 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[Multiply[2, p]]}
result:     Star[Multiply[-1, Power[c, n]], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #65 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[c, p], Power[x, m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #65 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[Power[c, 2], Multiply[-1, Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[c, p], Power[x, m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[d, x, Power[c, -1]]], p], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #55 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], IntegerQ[p]}
result:     Star[Multiply[-1, Power[d, p]], Subst[Int[Multiply[Power[Add[1, Multiply[c, x, Power[d, -1]]], p], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[-1, n, Power[2, -1]]], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #55 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], IntegerQ[p]}
result:     Star[Multiply[-1, Power[d, p]], Subst[Int[Multiply[Power[Add[1, Multiply[c, x, Power[d, -1]]], p], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[-1, n, Power[2, -1]]], Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #58 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `IntegerQ[p]`; `Or[IntegerQ[n], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d}, x], EqQ[Add[Multiply[a, c], d], 0], IntegerQ[p], IntegerQ[n], IntegerQ[m]}
result:     Star[Multiply[-1, Power[d, n]], Subst[Int[Multiply[Power[Add[d, Multiply[c, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #58 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `IntegerQ[p]`; `Or[IntegerQ[n], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d}, x], EqQ[Add[Multiply[a, c], d], 0], IntegerQ[p], IntegerQ[n], IntegerQ[m]}
result:     Star[Multiply[-1, Power[d, n]], Subst[Int[Multiply[Power[Add[d, Multiply[c, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #54 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `IntegerQ[p]`; `Or[IntegerQ[n], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d}, x], EqQ[Add[Multiply[a, c], d], 0], IntegerQ[p], IntegerQ[n]}
result:     Star[Multiply[-1, Power[d, n]], Subst[Int[Multiply[Power[Add[d, Multiply[c, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #54 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `IntegerQ[p]`; `Or[IntegerQ[n], GtQ[d, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d}, x], EqQ[Add[Multiply[a, c], d], 0], IntegerQ[p], IntegerQ[n]}
result:     Star[Multiply[-1, Power[d, n]], Subst[Int[Multiply[Power[Add[d, Multiply[c, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[p, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #63 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.64).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[m], IntegerQ[Multiply[2, p]]}
result:     Star[Multiply[-1, Power[c, n]], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #63 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.64).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[m], IntegerQ[Multiply[2, p]]}
result:     Star[Multiply[-1, Power[c, n]], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #80 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[c, p], Power[x, m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, x, Power[a, -1]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[x, Power[a, -1]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #80 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.63).

```
pattern:    Int[Multiply[Power[x_, m_], Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, m, n, p}, x], EqQ[Add[c, Multiply[Power[a, 2], d]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], Or[IntegerQ[p], GtQ[c, 0]], Not[IntegersQ[Multiply[2, p], Add[p, Multiply[n, Power[2, -1]]]]], Not[IntegerQ[m]]}
result:     Star[Multiply[-1, Power[c, p], Power[x, m], Power[Multiply[1, Power[x, -1]], m]], Subst[Int[Multiply[Power[Add[1, Multiply[-1, x, Power[a, -1]]], Add[p, Multiply[-1, n, Power[2, -1]]]], Power[Add[1, Multiply[x, Power[a, -1]]], Add[p, Multiply[n, Power[2, -1]]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #51 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, n}, x], Not[IntegerQ[n]], IntegerQ[m]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #51 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.59).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, n}, x], Not[IntegerQ[n]], IntegerQ[m]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #49 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.53).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[a, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[m]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #49 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.53).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[a, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[m]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #50 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule050ExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule050ExpOfArccothSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.51).

```
pattern:    Int[Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, n}, x], Not[IntegerQ[n]]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #50 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule050ExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule050ExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.51).

```
pattern:    Int[Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[{a, n}, x], Not[IntegerQ[n]]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #48 (release), real — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule048ExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule048ExpOfArccothSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.49).

```
pattern:    Int[Power[E, Multiply[n., Acoth[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[a, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.6 #48 (release), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_06Rule048ExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_06Rule048ExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.49).

```
pattern:    Int[Power[E, Multiply[n., Acoth[Multiply[a., x_]]]], x_symbol]
Rubi tests: {FreeQ[a, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Multiply[-1, Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, 2], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
