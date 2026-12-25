# Chapter01.Section01_02_01_02.ProofsVersion4_16Rules078To097: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsVersion4_16Rules078To097.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.1.2 #87 `rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting_holds_complex_integer_exponents`, `rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #87, `OSR.Rubi.rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules078To097` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d., Multiply[e., x_]], m_], Power[Sqrt[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{b, c, d, e}, x], NeQ[Add[Multiply[c, d], Multiply[-1, b, e]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]], LtQ[c, 0], RationalQ[b]}
result:     Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Multiply[Sqrt[Multiply[b, x]], Sqrt[Add[1, Multiply[c, Power[b, -1], x]]]], -1]], x]
```

### 1.2.1.2 #97 `rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex_integer_exponents`, `rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #97, `OSR.Rubi.rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules078To097` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d., Multiply[e., x_]], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Multiply[-2, Subst[Int[Multiply[1, Power[Add[Multiply[4, c, Power[d, 2]], Multiply[-1, 4, b, d, e], Multiply[4, a, Power[e, 2]], Multiply[-1, Power[x, 2]]], -1]], x], x, Multiply[Add[Multiply[2, a, e], Multiply[-1, b, d], Multiply[-1, Add[Multiply[2, c, d], Multiply[-1, b, e]], x]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]]]]
```
