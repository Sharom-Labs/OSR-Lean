# Chapter01.Section01_02_02_03.ProofsRules051To080OfQuadraticBinomialByExpansion: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules051To080OfQuadraticBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.2.2.3 #80 `rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #80, `OSR.Rubi.rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules051To080OfQuadraticBinomialByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], GtQ[a, 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Star[Sqrt[Multiply[-1, c]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[q, Multiply[c, Power[x, 2]]]], Sqrt[Add[q, Multiply[-1, c, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.2.3 #79 `rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #79, `OSR.Rubi.rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules051To080OfQuadraticBinomialByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[2, Sqrt[Multiply[-1, c]]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[b, q, Multiply[2, c, Power[x, 2]]]], Sqrt[Add[Multiply[-1, b], q, Multiply[-1, 2, c, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.2.3 #52 `rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #52, `OSR.Rubi.rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules051To080OfQuadraticBinomialByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NegQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[Add[d, Multiply[e, Power[x, 2]]], Power[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]]], -1]], x]]]
```
