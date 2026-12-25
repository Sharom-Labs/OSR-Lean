# Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower: 1.2.2.2 (d x)^m (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_02/ProofsRules026To041AndVersion4_16Rules001To005OfXPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.2.2 #34 `rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.2 #34, `OSR.Rubi.rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[2, Sqrt[Multiply[-1, c]]], Int[Multiply[Power[x, 2], Power[Multiply[Sqrt[Add[b, q, Multiply[2, c, Power[x, 2]]]], Sqrt[Add[Multiply[-1, b], q, Multiply[-1, 2, c, Power[x, 2]]]]], -1]], x]]]
```

### 1.2.2.2 #42 `rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting_holds_real_integer_exponents`, `rubi01_02_02_02Rule042XSquaredOverSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.2 #41, `OSR.Rubi.rubi01_02_02_02Rule041XSquaredOverSqrtQuarticTrinomialExpansion_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower` (similarity 0.79).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NegQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[Power[x, 2], Power[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]]], -1]], x]]]
```
