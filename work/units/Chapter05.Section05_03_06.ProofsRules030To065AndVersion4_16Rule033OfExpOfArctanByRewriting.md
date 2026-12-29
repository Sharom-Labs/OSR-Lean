# Chapter05.Section05_03_06.ProofsRules030To065AndVersion4_16Rule033OfExpOfArctanByRewriting: 5.3.6 Exponentials of inverse tangent

File: `OSR/Rubi/Chapter05/Section05_03_06/ProofsRules030To065AndVersion4_16Rule033OfExpOfArctanByRewriting.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

10 open tasks, easiest first.
### 5.3.6 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0]`; `Or[IntegerQ[p], GtQ[c, 0]]`; `NeQ[c, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.78).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]], GtQ[c, 0]}
result:     Star[Power[c, p], Int[Multiply[u, Power[Add[1, Multiply[-1, ImaginaryI, Power[Multiply[a, x], -1]]], p], Power[Add[1, Multiply[ImaginaryI, Power[Multiply[a, x], -1]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]
```

### 5.3.6 #65 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.76).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], IntegerQ[p]}
result:     Star[Power[d, p], Int[Multiply[u, Power[x, Multiply[2, p]], Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #35 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #48, `OSR.Rubi.rubi05_03_06Rule048XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.75).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]], Not[GtQ[c, 0]]}
result:     Star[Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], p], -1]], Int[Multiply[u, Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], Add[Multiply[ImaginaryI, n, Power[2, -1]], p]], Power[Multiply[Power[x, Multiply[2, p]], Power[Add[1, Multiply[ImaginaryI, a, x]], Multiply[ImaginaryI, n]]], -1]], x]]
```

### 5.3.6 #50 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_real`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.74).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Power[d, 2]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], IntegerQ[p]}
result:     Star[Power[d, p], Int[Multiply[u, Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #33 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #45, `OSR.Rubi.rubi05_03_06Rule045XPowerTimesExpOfArccotSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules044To070OfExpOfArccotAndXPowerBySubstitution` (similarity 0.72).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[Power[x_, 2], -1]]], p_], Power[E, Multiply[n_, Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[c, Multiply[-1, Power[a, 2], d]], 0], Not[IntegerQ[p]], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]], Not[GtQ[c, 0]]}
result:     Multiply[Power[x, Multiply[2, p]], Power[Add[c, Multiply[d, Power[Power[x, 2], -1]]], p], Power[Multiply[Power[Add[1, Multiply[-1, ImaginaryI, a, x]], p], Power[Add[1, Multiply[ImaginaryI, a, x]], p]], -1], Int[Multiply[u, Power[Power[x, Multiply[2, p]], -1], Power[Add[1, Multiply[-1, ImaginaryI, a, x]], p], Power[Add[1, Multiply[ImaginaryI, a, x]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]
```

### 5.3.6 #31 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_real`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `Or[IntegerQ[p], Defined[Log[c]]]`; `NeQ[c, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.71).

```
pattern:    Int[Multiply[u_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[Or[IntegerQ[p], GtQ[c, 0]]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]}
result:     Star[Multiply[Power[c, IntPart[p]], Power[Add[c, Multiply[d, Power[x, 2]]], FracPart[p]], Power[Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], FracPart[p]], -1]], Int[Multiply[u, Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]
```

### 5.3.6 #50 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Power[d, 2]], 0], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], IntegerQ[p]}
result:     Star[Power[d, p], Int[Multiply[u, Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #65 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `IntegerQ[p]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.69).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Acot[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]], IntegerQ[p]}
result:     Star[Power[d, p], Int[Multiply[u, Power[x, Multiply[2, p]], Power[Add[1, Multiply[1, Power[Multiply[Power[a, 2], Power[x, 2]], -1]]], p], Power[E, Multiply[n, Acot[Multiply[a, x]]]]], x]]
```

### 5.3.6 #31 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `Or[IntegerQ[p], Defined[Log[c]]]`; `NeQ[c, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #6, `OSR.Rubi.rubi05_03_06Rule006FunctionTimesLinearPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.68).

```
pattern:    Int[Multiply[u_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p_], Power[E, Multiply[n., Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[d, Multiply[Power[a, 2], c]], Not[Or[IntegerQ[p], GtQ[c, 0]]], Not[IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]]}
result:     Star[Multiply[Power[c, IntPart[p]], Power[Add[c, Multiply[d, Power[x, 2]]], FracPart[p]], Power[Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], FracPart[p]], -1]], Int[Multiply[u, Power[Add[1, Multiply[Power[a, 2], Power[x, 2]]], p], Power[E, Multiply[n, Atan[Multiply[a, x]]]]], x]]
```

### 5.3.6 #30 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting`. Current proof: `OSR.Rubi.rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex`.
- Review: `EqQ[d, Multiply[Power[a, 2], c]]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.3.6 #2, `OSR.Rubi.rubi05_03_06Rule002XPowerTimesExpOfArctanRewriting_holds_complex` in `OSR.Rubi.Chapter05.Section05_03_06.ProofsRules001To040OfExpOfArctanByRewriting` (similarity 0.66).

```
pattern:    Int[Multiply[u_, Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atan[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[d, Multiply[Power[a, 2], c]], Or[IntegerQ[p], GtQ[c, 0]], IntegerQ[Multiply[ImaginaryI, n, Power[2, -1]]]}
result:     Star[Multiply[Power[c, IntPart[p]], Power[Add[c, Multiply[d, Power[x, 2]]], FracPart[p]], Power[Multiply[Power[Add[1, Multiply[-1, ImaginaryI, a, x]], FracPart[p]], Power[Add[1, Multiply[ImaginaryI, a, x]], FracPart[p]]], -1]], Int[Multiply[u, Power[Add[1, Multiply[-1, ImaginaryI, a, x]], Add[p, Multiply[ImaginaryI, n, Power[2, -1]]]], Power[Add[1, Multiply[ImaginaryI, a, x]], Add[p, Multiply[-1, ImaginaryI, n, Power[2, -1]]]]], x]]
```
