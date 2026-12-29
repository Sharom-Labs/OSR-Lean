# Chapter07.Section07_03_03Version4_16.ProofsVersion4_16Rules002To056OfExpOfArccothAndXPower: 7.3.3 Exponentials of inverse hyperbolic tangent

File: `OSR/Rubi/Chapter07/Section07_03_03Version4_16/ProofsVersion4_16Rules002To056OfExpOfArccothAndXPower.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

16 open tasks, easiest first.
### 7.3.3 #53 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_real`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.76).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[p]}
result:     Multiply[Power[d, p], Int[Multiply[u, Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]]], x]]
```

### 7.3.3 #2 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.2 #17, `OSR.Rubi.rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_02.ProofsQuotientBySquareRoot` (similarity 0.74).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Int[Multiply[Power[x, m], Power[Add[1, Multiply[a, x]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]]]], -1]], x]
```

### 7.3.3 #4 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.6 #11, `OSR.Rubi.rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real` in `OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting` (similarity 0.7).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]}
result:     Int[Multiply[Power[x, m], Power[Add[1, Multiply[a, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.3 #50 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.2.8 #87, `OSR.Rubi.rubi01_01_02_08Rule087LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsSubstitutions` (similarity 0.69).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[IntegerQ[m]]}
result:     Multiply[-1, Power[x, m], Power[Multiply[1, Power[x, -1]], m], Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #51 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.2 #53, `OSR.Rubi.rubi01_01_03_02Rule053XSquaredOverFourthRootOfQuarticBinomialReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules026To054OfXSquared` (similarity 0.69).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m, n}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Multiply[-1, Power[x, m], Power[Multiply[1, Power[x, -1]], m], Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #55 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #47, `OSR.Rubi.rubi01_04_03Rule047QuadraticOverProductOfQuadraticBinomialAndSqrtCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.68).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Or[Or[IntegerQ[p], EqQ[p, Multiply[n, Power[2, -1]]]], EqQ[p, Add[Multiply[n, Power[2, -1]], 1]]], IntegerQ[Multiply[2, p]]}
result:     Multiply[-1, Power[c, n], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #52 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_real`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `EqQ[p, Multiply[n, Power[2, -1]]]`; `NeQ[p, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 2.3 #15, `OSR.Rubi.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm_holds_real` in `OSR.Rubi.Chapter02.Section02_03.ProofsRules001To098AndUnreleasedRule090AndVersion4_16Rules001To007InClosedForm` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[a, c], d], 0], EqQ[p, Multiply[n, Power[2, -1]]], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Add[1, Multiply[a, x]], Power[Add[c, Multiply[d, x]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, Add[p, 1]], -1]]
```

### 7.3.3 #56 (4.16.1), real — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.4.3 #47, `OSR.Rubi.rubi01_04_03Rule047QuadraticOverProductOfQuadraticBinomialAndSqrtCubicBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsSubstitutions` (similarity 0.66).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[m], Or[Or[Or[IntegerQ[p], EqQ[p, Multiply[n, Power[2, -1]]]], EqQ[p, Add[Multiply[n, Power[2, -1]], 1]]], LtQ[-5, m, -1]], IntegerQ[Multiply[2, p]]}
result:     Multiply[-1, Power[c, n], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #2 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule002XPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #13, `OSR.Rubi.rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.65).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n., Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]}
result:     Int[Multiply[Power[x, m], Power[Add[1, Multiply[a, x]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[Add[1, Multiply[-1, a, x]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[a, 2], Power[x, 2]]]]], -1]], x]
```

### 7.3.3 #50 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule050XPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.61).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m}, x], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Not[IntegerQ[m]]}
result:     Multiply[-1, Power[x, m], Power[Multiply[1, Power[x, -1]], m], Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[Add[n, 1], Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Sqrt[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #51 (4.16.1), complex — make the condition exact (medium)

- Rule: `integration.rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule051XPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.6).

```
pattern:    Int[Multiply[Power[x_, m_], Power[E, Multiply[n_, Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m, n}, x], Not[IntegerQ[n]], Not[IntegerQ[m]]}
result:     Multiply[-1, Power[x, m], Power[Multiply[1, Power[x, -1]], m], Subst[Int[Multiply[Power[Add[1, Multiply[x, Power[a, -1]]], Multiply[n, Power[2, -1]]], Power[Multiply[Power[x, Add[m, 2]], Power[Add[1, Multiply[-1, x, Power[a, -1]]], Multiply[n, Power[2, -1]]]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #4 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule004XPowerTimesExpOfArctanhRewriting_holds_complex`.
- Review: `Definedness and branch conditions of the written formula in OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedVersion4_16Rules002To055.`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #13, `OSR.Rubi.rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.52).

```
pattern:    Int[Multiply[Power[x_, m.], Power[E, Multiply[n_, Atanh[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, m, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]}
result:     Int[Multiply[Power[x, m], Power[Add[1, Multiply[a, x]], Multiply[n, Power[2, -1]]], Power[Power[Add[1, Multiply[-1, a, x]], Multiply[n, Power[2, -1]]], -1]], x]
```

### 7.3.3 #52 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule052LinearPowerTimesExpOfArccothClosedForm_holds_complex`.
- Review: `EqQ[Add[Multiply[a, c], d], 0]`; `EqQ[p, Multiply[n, Power[2, -1]]]`; `NeQ[p, -1]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.5).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n, p}, x], EqQ[Add[Multiply[a, c], d], 0], EqQ[p, Multiply[n, Power[2, -1]]], Not[IntegerQ[Multiply[n, Power[2, -1]]]]}
result:     Multiply[Add[1, Multiply[a, x]], Power[Add[c, Multiply[d, x]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]], Power[Multiply[a, Add[p, 1]], -1]]
```

### 7.3.3 #53 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule053FunctionTimesLinearPowerTimesExpOfArccothRewriting_holds_complex`.
- Review: `IntegerQ[p]`; `NeQ[d, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.5).

```
pattern:    Int[Multiply[u., Power[Add[c_, Multiply[d., x_]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, n}, x], EqQ[Add[Multiply[Power[a, 2], Power[c, 2]], Multiply[-1, Power[d, 2]]], 0], Not[IntegerQ[Multiply[n, Power[2, -1]]]], IntegerQ[p]}
result:     Multiply[Power[d, p], Int[Multiply[u, Power[x, p], Power[Add[1, Multiply[c, Power[Multiply[d, x], -1]]], p], Power[E, Multiply[n, Acoth[Multiply[a, x]]]]], x]]
```

### 7.3.3 #55 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule055BinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.46).

```
pattern:    Int[Multiply[Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], Or[Or[IntegerQ[p], EqQ[p, Multiply[n, Power[2, -1]]]], EqQ[p, Add[Multiply[n, Power[2, -1]], 1]]], IntegerQ[Multiply[2, p]]}
result:     Multiply[-1, Power[c, n], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, 2], -1]], x], x, Multiply[1, Power[x, -1]]]]
```

### 7.3.3 #56 (4.16.1), complex — make the condition exact (hard)

- Rule: `integration.rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution`. Current proof: `OSR.Rubi.rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex`.
- Review: `EqQ[Add[c, Multiply[a, d]], 0]`; `Or[IntegerQ[n], GtQ[c, 0]]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.3.3 #14, `OSR.Rubi.rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex` in `OSR.Rubi.Chapter07.Section07_03_03.ProofsRules013To014OfLinearByReduction` (similarity 0.45).

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[c_, Multiply[d., Power[x_, -1]]], p.], Power[E, Multiply[n., Acoth[Multiply[a., x_]]]]], x_symbol]
Rubi tests: {FreeQ[{a, c, d, p}, x], EqQ[Add[c, Multiply[a, d]], 0], IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]], IntegerQ[m], Or[Or[Or[IntegerQ[p], EqQ[p, Multiply[n, Power[2, -1]]]], EqQ[p, Add[Multiply[n, Power[2, -1]], 1]]], LtQ[-5, m, -1]], IntegerQ[Multiply[2, p]]}
result:     Multiply[-1, Power[c, n], Subst[Int[Multiply[Power[Add[c, Multiply[d, x]], Add[p, Multiply[-1, n]]], Power[Add[1, Multiply[-1, Power[x, 2], Power[Power[a, 2], -1]]], Multiply[n, Power[2, -1]]], Power[Power[x, Add[m, 2]], -1]], x], x, Multiply[1, Power[x, -1]]]]
```
