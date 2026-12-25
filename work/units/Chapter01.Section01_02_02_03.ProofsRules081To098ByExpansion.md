# Chapter01.Section01_02_02_03.ProofsRules081To098ByExpansion: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules081To098ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.2.3 #87 `rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real_integer_exponents`, `rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #84, `OSR.Rubi.rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules081To098ByExpansion` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], NegQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]]], -1]], x]]]
```

### 1.2.2.3 #101 `rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_real_integer_exponents`, `rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #105, `OSR.Rubi.rubi01_02_02_03Rule105OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsLocallyConstantFactor` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[d_, Multiply[e., Power[x_, 2]]]], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[Sqrt[Add[d, Multiply[e, Power[x, 2]]]], Power[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]]], -1]], x]]]
```
