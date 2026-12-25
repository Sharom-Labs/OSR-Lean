# Chapter01.Section01_04_03.ProofsRules029To053ByExpansion: 1.4.3 Miscellaneous algebraic functions

File: `OSR/Rubi/Chapter01/Section01_04_03/ProofsRules029To053ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

8 open rules, easiest first.
### 1.4.3 #29 `rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.4.3 #48, `OSR.Rubi.rubi01_04_03Rule048SqrtCubicBinomialOverLinearExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 0.82).
- Finding: Same pattern, guards and result as integration.rubi01_04_03Rule029SqrtOfLinearInSqrtQuadraticBinomialClosedFormCopyFrom01_03_03.

```
pattern:    Int[Sqrt[Add[a_, Multiply[b., Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], c]], 0]}
result:     Add[Multiply[2, Power[b, 2], d, Power[x, 3], Power[Multiply[3, Power[Add[a, Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]], Multiply[3, Power[2, -1]]]], -1]], Multiply[2, a, x, Power[Sqrt[Add[a, Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]], -1]]]
```

### 1.4.3 #31 `rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.3 #31, `OSR.Rubi.rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 1.0).
- Finding: Same pattern, guards and result as integration.rubi01_04_03Rule031SqrtOfProductOfXAndSumOfXAndSqrtQuadraticBinomialOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom01_03_03.

```
pattern:    Int[Multiply[Sqrt[Multiply[e., x_, Add[Multiply[a., x_], Multiply[b., Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]]], Power[Multiply[x_, Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], d]], 0], EqQ[Add[Multiply[Power[b, 2], c, e], a], 0]}
result:     Int[Multiply[Sqrt[Add[Multiply[a, e, Power[x, 2]], Multiply[b, e, x, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]], Power[Multiply[x, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]], -1]], x]
```

### 1.4.3 #30 `rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex_integer_exponents`, `rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.3 #30, `OSR.Rubi.rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 1.0).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[Sqrt[Add[Multiply[a., Power[x_, 2]], Multiply[b., x_, Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]]]], Power[Multiply[x_, Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], d]], 0], EqQ[Add[Multiply[Power[b, 2], c], a], 0]}
result:     Star[Multiply[Sqrt[2], b, Power[a, -1]], Subst[Int[Multiply[1, Power[Sqrt[Add[1, Multiply[Power[x, 2], Power[a, -1]]]], -1]], x], x, Add[Multiply[a, x], Multiply[b, Sqrt[Add[c, Multiply[d, Power[x, 2]]]]]]]]
```

### 1.4.3 #52 `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.7 #7, `OSR.Rubi.rubi01_02_02_07Rule007QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_07.ProofsRules007To022OfQuadraticBinomialByExpansion` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[e_, Multiply[f., x_]], Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[d, e], Multiply[c, f]], 0], EqQ[Add[Multiply[2, b, Power[c, 3]], Multiply[-1, a, Power[d, 3]]], 0]}
result:     Add[Multiply[Sqrt[3], f, Atan[Multiply[Add[1, Multiply[2, Rt[b, 3], Add[Multiply[2, c], Multiply[d, x]], Power[Multiply[d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Rt[b, 3], d], -1]], Multiply[f, Log[Add[c, Multiply[d, x]]], Power[Multiply[Rt[b, 3], d], -1]], Multiply[-1, 3, f, Log[Add[Multiply[Rt[b, 3], Add[Multiply[2, c], Multiply[d, x]]], Multiply[-1, d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Rt[b, 3], d], -1]]]
```

### 1.4.3 #50 `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_real_integer_exponents`, `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.3 #47, `OSR.Rubi.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, Power[c, 3]], Multiply[a, Power[d, 3]]], 0]}
result:     Add[Multiply[Sqrt[3], Atan[Multiply[Add[1, Multiply[-1, Power[2, Multiply[1, Power[3, -1]]], Rt[b, 3], Add[c, Multiply[-1, d, x]], Power[Multiply[d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Power[2, Multiply[4, Power[3, -1]]], Rt[b, 3], c], -1]], Multiply[Log[Multiply[Power[Add[c, Multiply[d, x]], 2], Add[c, Multiply[-1, d, x]]]], Power[Multiply[Power[2, Multiply[7, Power[3, -1]]], Rt[b, 3], c], -1]], Multiply[-1, 3, Log[Add[Multiply[Rt[b, 3], Add[c, Multiply[-1, d, x]]], Multiply[Power[2, Multiply[2, Power[3, -1]]], d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[Power[2, Multiply[7, Power[3, -1]]], Rt[b, 3], c], -1]]]
```

### 1.4.3 #49 `rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_complex_integer_exponents`, `rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 3 residual integral(s).
- Closest proved rule: 1.4.3 #49, `OSR.Rubi.rubi01_04_03Rule049SqrtCubicBinomialOverLinearExpansion_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 1.0).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 3]]]], Power[Add[c_, Multiply[d., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, Power[c, 3]], Multiply[-1, a, Power[d, 3]]], 0]}
result:     Add[Star[Multiply[b, Power[d, -1]], Int[Multiply[Power[x, 2], Power[Sqrt[Add[a, Multiply[b, Power[x, 3]]]], -1]], x]], Star[Multiply[b, c, Power[Power[d, 3], -1]], Int[Multiply[Add[c, Multiply[-1, d, x]], Power[Sqrt[Add[a, Multiply[b, Power[x, 3]]]], -1]], x]], Multiply[-1, Star[Multiply[Add[Multiply[b, Power[c, 3]], Multiply[-1, a, Power[d, 3]]], Power[Power[d, 3], -1]], Int[Multiply[1, Power[Multiply[Add[c, Multiply[d, x]], Sqrt[Add[a, Multiply[b, Power[x, 3]]]]], -1]], x]]]]
```

### 1.4.3 #43 `rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_real_integer_exponents`, `rubi01_04_03Rule043LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.3 #41, `OSR.Rubi.rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[e_, Multiply[f., x_]], Power[Multiply[Add[c_, Multiply[d., x_]], Sqrt[Add[a_, Multiply[b., Power[x_, 3]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[d, e], Multiply[-1, c, f]], 0], EqQ[Add[Multiply[b, Power[e, 3]], Multiply[-1, 2, Add[5, Multiply[3, Sqrt[3]]], a, Power[f, 3]]], 0], NeQ[Add[Multiply[b, Power[c, 3]], Multiply[-1, 2, Add[5, Multiply[-1, 3, Sqrt[3]]], a, Power[d, 3]]], 0]}
result:     With[{Set[q, Simplify[Multiply[Add[1, Sqrt[3]], f, Power[e, -1]]]]}, Star[Multiply[4, Power[3, Multiply[1, Power[4, -1]]], Sqrt[Add[2, Multiply[-1, Sqrt[3]]]], f, Add[1, Multiply[q, x]], Sqrt[Multiply[Add[1, Multiply[-1, q, x], Multiply[Power[q, 2], Power[x, 2]]], Power[Power[Add[1, Sqrt[3], Multiply[q, x]], 2], -1]]], Power[Multiply[q, Sqrt[Add[a, Multiply[b, Power[x, 3]]]], Sqrt[Multiply[Add[1, Multiply[q, x]], Power[Power[Add[1, Sqrt[3], Multiply[q, x]], 2], -1]]]], -1]], Subst[Int[Multiply[1, Power[Multiply[Add[Multiply[Add[1, Multiply[-1, Sqrt[3]]], d], Multiply[-1, c, q], Multiply[Add[Multiply[Add[1, Sqrt[3]], d], Multiply[-1, c, q]], x]], Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], Sqrt[Add[7, Multiply[-1, 4, Sqrt[3]], Power[x, 2]]]], -1]], x], x, Multiply[Add[-1, Sqrt[3], Multiply[-1, q, x]], Power[Add[1, Sqrt[3], Multiply[q, x]], -1]]]]]
```

### 1.4.3 #44 `rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_real_integer_exponents`, `rubi01_04_03Rule044LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.4.3 #41, `OSR.Rubi.rubi01_04_03Rule041LinearOverProductOfLinearAndSqrtCubicBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsRules029To053ByExpansion` (similarity 0.74).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[e_, Multiply[f., x_]], Power[Multiply[Add[c_, Multiply[d., x_]], Sqrt[Add[a_, Multiply[b., Power[x_, 3]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[d, e], Multiply[-1, c, f]], 0], EqQ[Add[Multiply[b, Power[e, 3]], Multiply[-1, 2, Add[5, Multiply[-1, 3, Sqrt[3]]], a, Power[f, 3]]], 0], NeQ[Add[Multiply[b, Power[c, 3]], Multiply[-1, 2, Add[5, Multiply[3, Sqrt[3]]], a, Power[d, 3]]], 0]}
result:     With[{Set[q, Simplify[Multiply[Add[-1, Sqrt[3]], f, Power[e, -1]]]]}, Star[Multiply[4, Power[3, Multiply[1, Power[4, -1]]], Sqrt[Add[2, Sqrt[3]]], f, Add[1, Multiply[-1, q, x]], Sqrt[Multiply[Add[1, Multiply[q, x], Multiply[Power[q, 2], Power[x, 2]]], Power[Power[Add[1, Multiply[-1, Sqrt[3]], Multiply[-1, q, x]], 2], -1]]], Power[Multiply[q, Sqrt[Add[a, Multiply[b, Power[x, 3]]]], Sqrt[Multiply[-1, Add[1, Multiply[-1, q, x]], Power[Power[Add[1, Multiply[-1, Sqrt[3]], Multiply[-1, q, x]], 2], -1]]]], -1]], Subst[Int[Multiply[1, Power[Multiply[Add[Multiply[Add[1, Sqrt[3]], d], Multiply[c, q], Multiply[Add[Multiply[Add[1, Multiply[-1, Sqrt[3]]], d], Multiply[c, q]], x]], Sqrt[Add[1, Multiply[-1, Power[x, 2]]]], Sqrt[Add[7, Multiply[4, Sqrt[3]], Power[x, 2]]]], -1]], x], x, Multiply[Add[1, Sqrt[3], Multiply[-1, q, x]], Power[Add[-1, Sqrt[3], Multiply[q, x]], -1]]]]]
```
