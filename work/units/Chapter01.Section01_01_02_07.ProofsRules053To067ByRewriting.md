# Chapter01.Section01_01_02_07.ProofsRules053To067ByRewriting: 1.1.2.7 (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_07/ProofsRules053To067ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.1.2.7 #60 `rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.7 #60, `OSR.Rubi.rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules003To063ByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[c_, Multiply[d., x_]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[b, Power[a, -1]]], Not[GtQ[a, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], Int[Multiply[Sqrt[Add[c, Multiply[d, x]]], Power[Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]], -1]], x]]
```

### 1.1.2.7 #63 `rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.7 #63, `OSR.Rubi.rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules003To063ByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[c_, Multiply[d., x_]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[b, Power[a, -1]]], Not[GtQ[a, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]]], -1]], x]]
```

### 1.1.2.7 #52 `rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_02_07Rule052OneOverProductOfLinearAndCubeRootOfQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.2.3 #47, `OSR.Rubi.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, Power[c, 2]], Multiply[-1, 3, a, Power[d, 2]]], 0]}
result:     With[{Set[q, Rt[Multiply[6, Power[b, 2], Power[d, 2], Power[Power[c, 2], -1]], 3]]}, Add[Multiply[-1, Sqrt[3], b, d, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[2, b, Add[c, Multiply[-1, d, x]], Power[Multiply[Sqrt[3], c, q, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Multiply[Power[c, 2], Power[q, 2]], -1]], Multiply[-1, 3, b, d, Log[Add[c, Multiply[d, x]]], Power[Multiply[2, Power[c, 2], Power[q, 2]], -1]], Multiply[3, b, d, Log[Add[Multiply[b, c], Multiply[-1, b, d, x], Multiply[-1, c, q, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Power[c, 2], Power[q, 2]], -1]]]]
```
