# Chapter01.Section01_01_01_03.ProofsRules056To069AndVersion4_16Rule053: 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p

File: `OSR/Rubi/Chapter01/Section01_01_01_03/ProofsRules056To069AndVersion4_16Rule053.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.1.1.3 #68 `rubi01_01_01_03Rule068ThreeLinearPowersSubstitution` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule068ThreeLinearPowersSubstitution_holds_real_integer_exponents`, `rubi01_01_01_03Rule068ThreeLinearPowersSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.3 #35, `OSR.Rubi.rubi01_01_01_03Rule035OneOverProductOfLinearAndSqrtLinearAndFourthRootOfLinearSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRootSubstitutions` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Add[e., Multiply[f., x_]], p_]], x_]
conditions: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], EqQ[p, n], EqQ[Add[Multiply[b, d, e], Multiply[b, c, f], Multiply[-1, 2, a, d, f]], 0], EqQ[Add[Multiply[d, e], Multiply[c, f]], 0], GtQ[c, 0], GtQ[e, 0]}
result:     Star[Multiply[1, Power[b, -1]], Subst[Int[Multiply[Power[x, m], Power[Add[Multiply[c, e], Multiply[-1, Power[Add[Multiply[d, e], Multiply[c, f]], 2], Power[Multiply[4, d, f], -1]], Multiply[d, f, Power[x, 2], Power[Power[b, 2], -1]]], n]], x], x, Add[a, Multiply[b, x]]]]
```

### 1.1.1.3 #69 `rubi01_01_01_03Rule069ThreeLinearPowersSubstitution` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule069ThreeLinearPowersSubstitution_holds_complex_integer_exponents`, `rubi01_01_01_03Rule069ThreeLinearPowersSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.3 #69, `OSR.Rubi.rubi01_01_01_03Rule069ThreeLinearPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules056To069AndVersion4_16Rule053` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[a., Multiply[b., x_]], m_], Power[Add[c., Multiply[d., x_]], n_], Power[Add[e., Multiply[f., x_]], p_]], x_]
conditions: {FreeQ[{a, b, c, d, e, f, m, n, p}, x], EqQ[p, n], EqQ[Add[Multiply[b, d, e], Multiply[b, c, f], Multiply[-1, 2, a, d, f]], 0]}
result:     Star[Multiply[Power[Add[c, Multiply[d, x]], n], Power[Add[e, Multiply[f, x]], p], Power[Multiply[b, Power[Add[Multiply[c, e], Multiply[Add[Multiply[d, e], Multiply[c, f]], x], Multiply[d, f, Power[x, 2]]], n]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[Multiply[c, e], Multiply[-1, Power[Add[Multiply[d, e], Multiply[c, f]], 2], Power[Multiply[4, d, f], -1]], Multiply[d, f, Power[x, 2], Power[Power[b, 2], -1]]], n]], x], x, Add[a, Multiply[b, x]]]]
```

### 1.1.1.3 #55 `rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.3 #49, `OSR.Rubi.rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules025To056AndVersion4_16Rules012To049OfLinearPower` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], Multiply[1, Power[3, -1]]], Power[Add[e., Multiply[f., x_]], Multiply[1, Power[3, -1]]]], -1]], x_]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[2, b, d, e], Multiply[-1, b, c, f], Multiply[-1, a, d, f]], 0]}
result:     With[{Set[q, Rt[Multiply[b, Add[Multiply[b, e], Multiply[-1, a, f]], Power[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], -1]], 3]]}, Add[Multiply[-1, Log[Add[a, Multiply[b, x]]], Power[Multiply[2, q, Add[Multiply[b, c], Multiply[-1, a, d]]], -1]], Multiply[-1, Sqrt[3], Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[2, q, Power[Add[c, Multiply[d, x]], Multiply[2, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[e, Multiply[f, x]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Multiply[2, q, Add[Multiply[b, c], Multiply[-1, a, d]]], -1]], Multiply[3, Log[Add[Multiply[q, Power[Add[c, Multiply[d, x]], Multiply[2, Power[3, -1]]]], Multiply[-1, Power[Add[e, Multiply[f, x]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[4, q, Add[Multiply[b, c], Multiply[-1, a, d]]], -1]]]]
```
