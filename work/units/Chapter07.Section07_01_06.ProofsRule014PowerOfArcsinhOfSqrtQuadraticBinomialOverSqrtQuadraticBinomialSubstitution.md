# Chapter07.Section07_01_06.ProofsRule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution: 7.1.6 Miscellaneous inverse hyperbolic sine

File: `OSR/Rubi/Chapter07/Section07_01_06/ProofsRule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

2 open tasks, easiest first.
### 7.1.6 #14 (release), real — make the condition exact (medium)

- Rule: `integration.rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #16, `OSR.Rubi.rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Asinh[Sqrt[Add[-1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[-1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Multiply[b, Power[x, 2]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Asinh[x], n], Power[Sqrt[Add[1, Power[x, 2]]], -1]], x], x, Sqrt[Add[-1, Multiply[b, Power[x, 2]]]]]]
```

### 7.1.6 #14 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 7.1.6 #16, `OSR.Rubi.rubi07_01_06Rule016XPowerTimesExpOfPowerOfArcsinhOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter07.Section07_01_06.ProofsRules012To016OfExpOfPowerOfArcsinhOfLinearBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Asinh[Sqrt[Add[-1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[-1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Multiply[b, Power[x, 2]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Asinh[x], n], Power[Sqrt[Add[1, Power[x, 2]]], -1]], x], x, Sqrt[Add[-1, Multiply[b, Power[x, 2]]]]]]
```
