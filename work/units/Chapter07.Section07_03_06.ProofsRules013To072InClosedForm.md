# Chapter07.Section07_03_06.ProofsRules013To072InClosedForm: 7.3.6 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_06/ProofsRules013To072InClosedForm.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

18 open tasks, easiest first.
### 7.3.6 #72 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0], NeQ[Power[n, 2], 1]}
result:     Multiply[-1, Add[n, Multiply[2, Add[p, 1], a, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[Power[a, 3], c, Power[n, 2], Add[Power[n, 2], Multiply[-1, 1]]], -1]]
```

### 7.3.6 #72 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0], NeQ[Power[n, 2], 1]}
result:     Multiply[-1, Add[n, Multiply[2, Add[p, 1], a, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[Power[a, 3], c, Power[n, 2], Add[Power[n, 2], Multiply[-1, 1]]], -1]]
```

### 7.3.6 #25 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[n, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[1, Multiply[-1, a, n, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, d, n, Add[Power[n, 2], Multiply[-1, 1]]], -1]]
```

### 7.3.6 #25 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[n, 0]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, 2], Power[Add[c_, Multiply[d., Power[x_, 2]]], p.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], EqQ[Add[Power[n, 2], Multiply[2, Add[p, 1]]], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[1, Multiply[-1, a, n, x]], Power[Add[c, Multiply[d, Power[x, 2]]], Add[p, 1]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, d, n, Add[Power[n, 2], Multiply[-1, 1]]], -1]]
```

### 7.3.6 #13 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #13 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #22 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[1, Multiply[-1, a, n, x]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[d, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #22 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[1, Multiply[-1, a, n, x]], Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[d, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #56 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `EqQ[p, Multiply[n, Power[2, -1]]]`; `NeQ[p, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[a, c], d], 0], Not[IntegerQ[p]], EqQ[p, Multiply[n, Power[2, -1]]]}
result:     Multiply[Add[1, Multiply[a, x]], Power[Add[c, Multiply[d, x]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, Add[p, 1]], -1]]
```

### 7.3.6 #56 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `EqQ[p, Multiply[n, Power[2, -1]]]`; `NeQ[p, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.65).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[a, c], d], 0], Not[IntegerQ[p]], EqQ[p, Multiply[n, Power[2, -1]]]}
result:     Multiply[Add[1, Multiply[a, x]], Power[Add[c, Multiply[d, x]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, Add[p, 1]], -1]]
```

### 7.3.6 #70 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.64).

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[-1, Add[1, Multiply[-1, a, n, x]], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #70 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.64).

```
pattern:    Int[Multiply[x_, Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[-1, Add[1, Multiply[-1, a, n, x]], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[Power[a, 2], c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #68 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.62).

```
pattern:    Int[Multiply[Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #68 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[Power[n, 2], 1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.62).

```
pattern:    Int[Multiply[Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[n]]}
result:     Multiply[Add[n, Multiply[-1, a, x]], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, c, Add[Power[n, 2], Multiply[-1, 1]], Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]]
```

### 7.3.6 #15 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.61).

```
pattern:    Int[Multiply[Power[E, Multiply[n., Atanh[Multiply[a., x_]]]], Power[Add[c_, Multiply[d., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, c, n], -1]]
```

### 7.3.6 #15 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[n, 0]`; `NeQ[a, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.61).

```
pattern:    Int[Multiply[Power[E, Multiply[n., Atanh[Multiply[a., x_]]]], Power[Add[c_, Multiply[d., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[E, Multiply[n, Atanh[Multiply[a, x]]]], Power[Multiply[a, c, n], -1]]
```

### 7.3.6 #67 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.58).

```
pattern:    Int[Multiply[Power[E, Multiply[n., Acoth[Multiply[a., x_]]]], Power[Add[c_, Multiply[d., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, c, n], -1]]
```

### 7.3.6 #67 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm`. Current proof: `OSR.Rubi.rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[a, 2], c], d], 0]`; `NeQ[n, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.58).

```
pattern:    Int[Multiply[Power[E, Multiply[n., Acoth[Multiply[a., x_]]]], Power[Add[c_, Multiply[d., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], c], d], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, c, n], -1]]
```
