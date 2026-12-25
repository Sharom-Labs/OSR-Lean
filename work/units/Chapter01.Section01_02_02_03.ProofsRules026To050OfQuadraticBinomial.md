# Chapter01.Section01_02_02_03.ProofsRules026To050OfQuadraticBinomial: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules026To050OfQuadraticBinomial.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.2.3 #33 `rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #33, `OSR.Rubi.rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules026To050OfQuadraticBinomial` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], GtQ[a, 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Multiply[-1, a, c], 2]]}, Star[Sqrt[Multiply[-1, c]], Int[Multiply[Add[d, Multiply[e, Power[x, 2]]], Power[Multiply[Sqrt[Add[q, Multiply[c, Power[x, 2]]]], Sqrt[Add[q, Multiply[-1, c, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.2.3 #32 `rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #32, `OSR.Rubi.rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules026To050OfQuadraticBinomial` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[2, Sqrt[Multiply[-1, c]]], Int[Multiply[Add[d, Multiply[e, Power[x, 2]]], Power[Multiply[Sqrt[Add[b, q, Multiply[2, c, Power[x, 2]]]], Sqrt[Add[Multiply[-1, b], q, Multiply[-1, 2, c, Power[x, 2]]]]], -1]], x]]]
```
