# Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 1.2.1.2 #25 `rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #25, `OSR.Rubi.rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m.], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m, p}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0], Or[IntegerQ[p], And[And[GtQ[a, 0], GtQ[d, 0]], LtQ[c, 0]]]}
result:     Int[ExpandIntegrand[Multiply[Power[Add[d, Multiply[e, x]], Add[m, p]], Power[Add[Multiply[a, Power[d, -1]], Multiply[c, Power[e, -1], x]], p]], x], x]
```

### 1.2.1.2 #17 `rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex_integer_exponents`, `rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #17, `OSR.Rubi.rubi01_02_01_02Rule017OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d_, Multiply[e., x_]]], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], LtQ[Multiply[c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], 0]}
result:     Star[Multiply[4, Power[e, -1], Sqrt[Multiply[-1, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]]], Subst[Int[Multiply[1, Power[Sqrt[Simp[Add[1, Multiply[-1, Power[b, 2], Power[x, 4], Power[Multiply[Power[d, 2], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]]], x]], -1]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```

### 1.2.1.2 #18 `rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution_holds_complex_integer_exponents`, `rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #18, `OSR.Rubi.rubi01_02_01_02Rule018SqrtLinearOverSqrtQuadraticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[d_, Multiply[e., x_]]], Power[Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], LtQ[Multiply[c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], 0]}
result:     Star[Multiply[4, Power[e, -1], Sqrt[Multiply[-1, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]]], Subst[Int[Multiply[Power[x, 2], Power[Sqrt[Simp[Add[1, Multiply[-1, Power[b, 2], Power[x, 4], Power[Multiply[Power[d, 2], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]]], x]], -1]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```

### 1.2.1.2 #19 `rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting_holds_complex_integer_exponents`, `rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #19, `OSR.Rubi.rubi01_02_01_02Rule019LinearPowerOverSqrtQuadraticRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules019To079AndVersion4_16Rule064OfSqrtQuadraticAndLinearPowerByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]]}
result:     Star[Multiply[Sqrt[Multiply[-1, c, Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1]], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Sqrt[Add[Multiply[-1, a, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], Multiply[-1, b, c, x, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], Multiply[-1, Power[c, 2], Power[x, 2], Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]]], -1]], x]]
```
