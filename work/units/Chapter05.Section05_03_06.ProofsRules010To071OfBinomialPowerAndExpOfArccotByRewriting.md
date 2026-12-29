# Chapter05.Section05_03_06.ProofsRules010To071OfBinomialPowerAndExpOfArccotByRewriting: 5.3.6 Exponentials of inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_06/ProofsRules010To071OfBinomialPowerAndExpOfArccotByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

10 open tasks, easiest first.
### 5.3.6 #54 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting_holds_real`.
- Review: `Or[IntegerQ[p], Defined[Log[c]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.82).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[Or[IntegerQ[p], GtQ[c, 0]]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[x, -1]]], p], Power[Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], -1]], Int[Multiply[Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #56 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_real`.
- Review: `Or[IntegerQ[p], Defined[Log[c]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.82).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[Or[IntegerQ[p], GtQ[c, 0]]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[x, -1]]], p], Power[Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], -1]], Int[Multiply[u, Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #10 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.77).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[x, p], Power[Add[c, Multiply[d, Power[x, -1]]], p], Power[Power[Add[1, Multiply[c, x, Power[d, -1]]], p], -1]], Int[Multiply[u, Power[Power[x, p], -1], Power[Add[1, Multiply[c, x, Power[d, -1]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]
```

### 5.3.6 #66 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.75).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[x, 2]]], p], Power[Multiply[Power[x, Multiply[2, p]], Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p]], -1]], Int[Multiply[u, Power[x, Multiply[2, p]], Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #54 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `Or[IntegerQ[p], Defined[Log[c]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.73).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[Or[IntegerQ[p], GtQ[c, 0]]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[x, -1]]], p], Power[Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], -1]], Int[Multiply[Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #56 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `Or[IntegerQ[p], Defined[Log[c]]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.73).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, -1]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Power[c, 2], Multiply[Power[a, 2], Power[d, 2]]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[Or[IntegerQ[p], GtQ[c, 0]]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[x, -1]]], p], Power[Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], -1]], Int[Multiply[u, Power[Add[1, Multiply[d, Power[Multiply[c, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #71 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_real`.
- Review: `EqQ[c, Multiply[Power[a, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.71).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[c, Multiply[Power[a, 2], d]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[Or[IntegerQ[p], GtQ[c, 0]]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], -1]], Int[Multiply[u, Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #36 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.68).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0], Not[IntegerQ[p]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]}
result:     Star[Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], p], -1]], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]
```

### 5.3.6 #51 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.67).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., x_]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Power[d, 2]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, x]], p], Power[Multiply[Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p]], -1]], Int[Multiply[u, Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #71 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `EqQ[c, Multiply[Power[a, 2], d]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.65).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[c, Multiply[Power[a, 2], d]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], Not[Or[IntegerQ[p], GtQ[c, 0]]]}
result:     Star[Multiply[Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], -1]], Int[Multiply[u, Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```
