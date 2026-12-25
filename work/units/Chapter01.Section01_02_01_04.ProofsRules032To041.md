# Chapter01.Section01_02_01_04.ProofsRules032To041: 1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q

File: `OSR/Rubi/Chapter01/Section01_02_01_04/ProofsRules032To041.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.1.4 #36 `rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting_holds_real_integer_exponents`, `rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.4 #28, `OSR.Rubi.rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031` (similarity 0.82).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Sqrt[Add[d_, Multiply[e., x_], Multiply[f., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Power[e, 2], Multiply[-1, 4, d, f]], 0]}
result:     With[{Set[r, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[b, r, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, r], x]]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[b, r, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, r], x]]], Sqrt[Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.1.4 #37 `rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting_holds_real_integer_exponents`, `rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #101, `OSR.Rubi.rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules081To098ByExpansion` (similarity 0.82).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]]], Sqrt[Add[d_, Multiply[f., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, f}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]}
result:     With[{Set[r, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[b, r, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, r], x]]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[b, r, Multiply[2, c, x]]], Sqrt[Add[Multiply[2, a], Multiply[Add[b, r], x]]], Sqrt[Add[d, Multiply[f, Power[x, 2]]]]], -1]], x]]]
```
