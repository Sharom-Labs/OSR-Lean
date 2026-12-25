# Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsVersion4_16Rules057To067OfLinearPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 1.2.1.2 #62 `rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex_integer_exponents`, `rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #62, `OSR.Rubi.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 1.0).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[d_, Multiply[e., x_]]], Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], LtQ[Multiply[c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], 0]}
result:     Multiply[4, Power[e, -1], Sqrt[Multiply[-1, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]], Subst[Int[Multiply[1, Power[Sqrt[Simp[Add[1, Multiply[-1, Power[b, 2], Power[x, 4], Power[Multiply[Power[d, 2], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]]], x]], -1]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```

### 1.2.1.2 #63 `rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution_holds_complex_integer_exponents`, `rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #63, `OSR.Rubi.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution_holds_real_integer_exponents` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules057To067OfLinearPower` (similarity 1.0).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[Sqrt[Add[d_, Multiply[e., x_]]], Power[Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], LtQ[Multiply[c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], 0]}
result:     Multiply[4, Power[e, -1], Sqrt[Multiply[-1, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]], Subst[Int[Multiply[Power[x, 2], Power[Sqrt[Simp[Add[1, Multiply[-1, Power[b, 2], Power[x, 4], Power[Multiply[Power[d, 2], Add[Power[b, 2], Multiply[-1, 4, a, c]]], -1]]], x]], -1]], x], x, Sqrt[Add[d, Multiply[e, x]]]]]
```

### 1.2.1.2 #64 `rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting_holds_complex_integer_exponents`, `rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #64, `OSR.Rubi.rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules019To079AndVersion4_16Rule064OfSqrtQuadraticAndLinearPowerByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Sqrt[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Power[m, 2], Multiply[1, Power[4, -1]]]}
result:     Multiply[Sqrt[Multiply[-1, c, Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]], Power[Sqrt[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], -1], Int[Multiply[Power[Add[d, Multiply[e, x]], m], Power[Sqrt[Add[Multiply[-1, a, c, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], Multiply[-1, b, c, x, Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]], Multiply[-1, Power[c, 2], Power[x, 2], Power[Add[Power[b, 2], Multiply[-1, 4, a, c]], -1]]]], -1]], x]]
```

### 1.2.1.2 #68 `rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_02_01_02Version4_16Rule068OneOverProductOfLinearAndFourthRootOfQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.3.4 #69, `OSR.Rubi.rubi01_02_03_04Rule069XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules051To075OfXPowerAndBinomialPowerByExpansion` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., x_]], Power[Add[a., Multiply[c., Power[x_, 2]]], Multiply[1, Power[4, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e}, x], EqQ[Add[Multiply[c, Power[d, 2]], Multiply[2, a, Power[e, 2]]], 0], LtQ[a, 0]}
result:     Add[Multiply[1, Power[Multiply[2, Power[Multiply[-1, a], Multiply[1, Power[4, -1]]], e], -1], Atan[Multiply[Power[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]], Power[Add[1, Multiply[-1, c, d, x, Power[Multiply[2, a, e], -1]], Multiply[-1, Sqrt[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]]]]], -1]]]], Multiply[1, Power[Multiply[4, Power[Multiply[-1, a], Multiply[1, Power[4, -1]]], e], -1], Log[Multiply[Add[1, Multiply[-1, c, d, x, Power[Multiply[2, a, e], -1]], Sqrt[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]]], Multiply[-1, Power[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]]]], Power[Add[1, Multiply[-1, c, d, x, Power[Multiply[2, a, e], -1]], Sqrt[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]]], Power[Add[-1, Multiply[-1, c, Power[x, 2], Power[a, -1]]], Multiply[1, Power[4, -1]]]], -1]]]]]
```
