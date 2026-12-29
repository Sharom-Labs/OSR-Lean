# Chapter07.Section07_02_06.ProofsRules017To021BySubstitution: 7.2.6 Miscellaneous inverse hyperbolic cosine

File: `OSR/Rubi/Chapter07/Section07_02_06/ProofsRules017To021BySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 7.2.6 #21 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #16, `OSR.Rubi.rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[f_, Multiply[c., Power[Acosh[Add[a., Multiply[b., x_]]], n.]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, f}, x], IGtQ[m, 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[Add[Multiply[-1, a, Power[b, -1]], Multiply[Cosh[x], Power[b, -1]]], m], Power[f, Multiply[c, Power[x, n]]], Sinh[x]], x], x, Acosh[Add[a, Multiply[b, x]]]]]
```

### 7.2.6 #21 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule021XPowerTimesExpOfPowerOfArccoshOfLinearSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #16, `OSR.Rubi.rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[x_, m.], Power[f_, Multiply[c., Power[Acosh[Add[a., Multiply[b., x_]]], n.]]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, f}, x], IGtQ[m, 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[Add[Multiply[-1, a, Power[b, -1]], Multiply[Cosh[x], Power[b, -1]]], m], Power[f, Multiply[c, Power[x, n]]], Sinh[x]], x], x, Acosh[Add[a, Multiply[b, x]]]]]
```

### 7.2.6 #20 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #15, `OSR.Rubi.rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Power[f_, Multiply[c., Power[Acosh[Add[a., Multiply[b., x_]]], n.]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, f}, x], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[f, Multiply[c, Power[x, n]]], Sinh[x]], x], x, Acosh[Add[a, Multiply[b, x]]]]]
```

### 7.2.6 #20 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule020ExpOfPowerOfArccoshOfLinearSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #15, `OSR.Rubi.rubi07_01_06Rule015ExpOfPowerOfArcsinhOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Power[f_, Multiply[c., Power[Acosh[Add[a., Multiply[b., x_]]], n.]]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, f}, x], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[f, Multiply[c, Power[x, n]]], Sinh[x]], x], x, Acosh[Add[a, Multiply[b, x]]]]]
```

### 7.2.6 #17 (release), real — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_real`.
- Review: `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #12, `OSR.Rubi.rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Acosh[Multiply[a., Power[x_, p_]]], n.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, p}, x], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[p, -1]], Subst[Int[Multiply[Power[x, n], Tanh[x]], x], x, Acosh[Multiply[a, Power[x, p]]]]]
```

### 7.2.6 #17 (release), complex — make the condition exact (easy)

- Rule: `integration.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution_holds_complex`.
- Review: `NeQ[p, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #12, `OSR.Rubi.rubi07_01_06Rule012PowerOfArcsinhOfXPowerOverXSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (same family).

```
pattern:    Int[Multiply[Power[Acosh[Multiply[a., Power[x_, p_]]], n.], Power[x_, -1]], x_symbol]
Rubi tests: {FreeQ[{a, p}, x], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[p, -1]], Subst[Int[Multiply[Power[x, n], Tanh[x]], x], x, Acosh[Multiply[a, Power[x, p]]]]]
```

### 7.2.6 #19 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Acosh[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Add[-1, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]], Sqrt[Add[1, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Acosh[x], n], Power[Multiply[Sqrt[Add[-1, x]], Sqrt[Add[1, x]]], -1]], x], x, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]]
```

### 7.2.6 #19 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_02_06Rule019PowerOfArccoshOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.4.1 #9, `OSR.Rubi.rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_04_01.ProofsQuotientBySquareRoot` (similarity 0.67).
  Reason: For all other parameters the result has no value or is not an antiderivative of the integrand.

```
pattern:    Int[Multiply[Power[Acosh[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Add[-1, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]], Sqrt[Add[1, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Acosh[x], n], Power[Multiply[Sqrt[Add[-1, x]], Sqrt[Add[1, x]]], -1]], x], x, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]]
```
