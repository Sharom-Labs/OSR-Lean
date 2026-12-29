# Chapter05.Section05_01_03.ProofsRules017To024BySubstitution: 5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n

File: `OSR/Rubi/Chapter05/Section05_01_03/ProofsRules017To024BySubstitution.lean`. Claimed by: nobody (open).
Worked examples: [prove a rule](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn) or [make a condition exact](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#make-a-condition-exact).

8 open tasks, easiest first.
### 5.1.3 #23 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.78).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asin[Multiply[c, x]]]]]]
```

### 5.1.3 #24 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.2.1.2 #81, `OSR.Rubi.rubi01_02_01_02Rule081QuadraticPowerOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearShift` (similarity 0.78).
  Reason: Over ℝ, for all other parameters the result has no value; over ℂ the formula can fail for them.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[-1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acos[Multiply[c, x]]]]]]
```

### 5.1.3 #17 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #1, `OSR.Rubi.rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsRules001To002OfLinearBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sec[x]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.3 #17 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #1, `OSR.Rubi.rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsRules001To002OfLinearBySubstitution` (similarity 0.71).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Sec[x]], x], x, Asin[Multiply[c, x]]]]
```

### 5.1.3 #23 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #42, `OSR.Rubi.rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Asin[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Cos[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Asin[Multiply[c, x]]]]]]
```

### 5.1.3 #24 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[b, 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 1.1.3.4 #42, `OSR.Rubi.rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_complex` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules042To071OfTwoBinomialsAndXPowerByExpansion` (similarity 0.72).
  Reason: For all other parameters the result has no value.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., Power[x_, 2]]], p.], Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e, n}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[Multiply[2, p], 0]}
result:     Star[Multiply[-1, Power[Multiply[b, c], -1], Simp[Multiply[Power[Add[d, Multiply[e, Power[x, 2]]], p], Power[Power[Add[1, Multiply[-1, Power[c, 2], Power[x, 2]]], p], -1]]]], Subst[Int[Multiply[Power[x, n], Power[Sin[Add[Multiply[-1, a, Power[b, -1]], Multiply[x, Power[b, -1]]]], Add[Multiply[2, p], 1]]], x], x, Add[a, Multiply[b, Acos[Multiply[c, x]]]]]]
```

### 5.1.3 #18 (release), real — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_real`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #2, `OSR.Rubi.rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_real` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsRules001To002OfLinearBySubstitution` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Csc[x]], x], x, Acos[Multiply[c, x]]]]
```

### 5.1.3 #18 (release), complex — make the condition exact (medium)

- Rule: `integration.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution`. Current proof: `OSR.Rubi.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_complex`.
- Review: `EqQ[Add[Multiply[Power[c, 2], d], e], 0]`; `NeQ[c, 0]`.
- Done: Prove the written rule without the condition, or give exact parameters and a point satisfying Rubi’s tests that refute the written rule and prove the widest surviving variant. If the condition is necessary, explain why throughout the excluded domain. One failing point does not make a range exact.
- Closest exact range: 5.1.5 #2, `OSR.Rubi.rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_complex` in `OSR.Rubi.Chapter05.Section05_01_05.ProofsRules001To002OfLinearBySubstitution` (similarity 0.69).

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., Acos[Multiply[c., x_]]]], n.], Power[Add[d_, Multiply[e., Power[x_, 2]]], -1]], x_symbol]
Rubi tests: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[Power[c, 2], d], e], 0], IGtQ[n, 0]}
result:     Star[Multiply[-1, Power[Multiply[c, d], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, x]], n], Csc[x]], x], x, Acos[Multiply[c, x]]]]
```
