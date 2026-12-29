# Chapter05.Section05_01_06.ProofsRules032To033OfSqrtQuadraticBinomialBySubstitution: 5.1.6 Miscellaneous inverse sine

File: `OSR/Rubi/Chapter05/Section05_01_06/ProofsRules032To033OfSqrtQuadraticBinomialBySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

4 open tasks, easiest first.
### 5.1.6 #32 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.6 #34, `OSR.Rubi.rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_01_06.ProofsRules028To035BySubstitution` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Asin[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Multiply[-1, b, Power[x, 2]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Asin[x], n], Power[Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], -1]], x], x, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]]
```

### 5.1.6 #32 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_06Rule032PowerOfArcsinOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.6 #34, `OSR.Rubi.rubi05_01_06Rule034FunctionTimesExpOfPowerOfArcsinOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_06.ProofsRules028To035BySubstitution` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Asin[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Multiply[-1, b, Power[x, 2]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Asin[x], n], Power[Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], -1]], x], x, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]]
```

### 5.1.6 #33 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.6 #35, `OSR.Rubi.rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_01_06.ProofsRules028To035BySubstitution` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Acos[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Multiply[-1, b, Power[x, 2]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Acos[x], n], Power[Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], -1]], x], x, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]]
```

### 5.1.6 #33 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_06Rule033PowerOfArccosOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex`.
- Review: `NeQ[b, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.6 #35, `OSR.Rubi.rubi05_01_06Rule035FunctionTimesExpOfPowerOfArccosOfLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_06.ProofsRules028To035BySubstitution` (similarity 0.67).

```
pattern:    Int[Multiply[Power[Acos[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]]], n.], Power[Sqrt[Add[1, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
Rubi tests: {FreeQ[{b, n}, x]}
result:     Star[Multiply[Sqrt[Multiply[-1, b, Power[x, 2]]], Power[Multiply[b, x], -1]], Subst[Int[Multiply[Power[Acos[x], n], Power[Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], -1]], x], x, Sqrt[Add[1, Multiply[b, Power[x, 2]]]]]]
```
