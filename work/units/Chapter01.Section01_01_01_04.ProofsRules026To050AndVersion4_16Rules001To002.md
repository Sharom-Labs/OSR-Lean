# Chapter01.Section01_01_01_04.ProofsRules026To050AndVersion4_16Rules001To002: 1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q

File: `OSR/Rubi/Chapter01/Section01_01_01_04/ProofsRules026To050AndVersion4_16Rules001To002.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.1.4 #38 `rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution_holds_real_integer_exponents`, `rubi01_01_01_04Rule038SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.4 #36, `OSR.Rubi.rubi01_01_01_04Version4_16Rule036SqrtLinearOverProductOfLinearToThreeHalvesAndTwoSqrtsOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRootQuotient` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[c., Multiply[d., x_]]], Power[Multiply[Power[Add[a., Multiply[b., x_]], Multiply[3, Power[2, -1]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x]}
result:     Star[Multiply[-2, Sqrt[Add[c, Multiply[d, x]]], Sqrt[Multiply[-1, Add[Multiply[b, e], Multiply[-1, a, f]], Add[g, Multiply[h, x]], Power[Multiply[Add[Multiply[f, g], Multiply[-1, e, h]], Add[a, Multiply[b, x]]], -1]]], Power[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Sqrt[Add[g, Multiply[h, x]]], Sqrt[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[c, Multiply[d, x]], Power[Multiply[Add[Multiply[d, e], Multiply[-1, c, f]], Add[a, Multiply[b, x]]], -1]]]], -1]], Subst[Int[Multiply[Sqrt[Add[1, Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, 2], Power[Add[Multiply[d, e], Multiply[-1, c, f]], -1]]]], Power[Sqrt[Add[1, Multiply[-1, Add[Multiply[b, g], Multiply[-1, a, h]], Power[x, 2], Power[Add[Multiply[f, g], Multiply[-1, e, h]], -1]]]], -1]], x], x, Multiply[Sqrt[Add[e, Multiply[f, x]]], Power[Sqrt[Add[a, Multiply[b, x]]], -1]]]]
```

### 1.1.1.4 #31 `rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution_holds_complex_integer_exponents`, `rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.4 #31, `OSR.Rubi.rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitutionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules024To039AndVersion4_16Rules024To037OfSqrtLinear` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a., Multiply[b., x_]]], Sqrt[Add[c., Multiply[d., x_]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x]}
result:     Star[Multiply[2, Sqrt[Add[g, Multiply[h, x]]], Sqrt[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[c, Multiply[d, x]], Power[Multiply[Add[Multiply[d, e], Multiply[-1, c, f]], Add[a, Multiply[b, x]]], -1]]], Power[Multiply[Add[Multiply[f, g], Multiply[-1, e, h]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Multiply[-1, Add[Multiply[b, e], Multiply[-1, a, f]], Add[g, Multiply[h, x]], Power[Multiply[Add[Multiply[f, g], Multiply[-1, e, h]], Add[a, Multiply[b, x]]], -1]]]], -1]], Subst[Int[Multiply[1, Power[Multiply[Sqrt[Add[1, Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[x, 2], Power[Add[Multiply[d, e], Multiply[-1, c, f]], -1]]]], Sqrt[Add[1, Multiply[-1, Add[Multiply[b, g], Multiply[-1, a, h]], Power[x, 2], Power[Add[Multiply[f, g], Multiply[-1, e, h]], -1]]]]], -1]], x], x, Multiply[Sqrt[Add[e, Multiply[f, x]]], Power[Sqrt[Add[a, Multiply[b, x]]], -1]]]]
```
