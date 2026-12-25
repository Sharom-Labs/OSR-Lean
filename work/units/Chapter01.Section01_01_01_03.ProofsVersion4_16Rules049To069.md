# Chapter01.Section01_01_01_03.ProofsVersion4_16Rules049To069: 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p

File: `OSR/Rubi/Chapter01/Section01_01_01_03/ProofsVersion4_16Rules049To069.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.1.3 #70 `rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.3 #49, `OSR.Rubi.rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules025To056AndVersion4_16Rules012To049OfLinearPower` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a., Multiply[b., x_]], Multiply[1, Power[3, -1]]], Power[Add[c., Multiply[d., x_]], Multiply[2, Power[3, -1]]], Add[e., Multiply[f., x_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x]}
result:     With[{Set[q, Rt[Multiply[Add[Multiply[d, e], Multiply[-1, c, f]], Power[Add[Multiply[b, e], Multiply[-1, a, f]], -1]], 3]]}, Add[Multiply[-1, Sqrt[3], q, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[2, q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Add[Multiply[d, e], Multiply[-1, c, f]], -1]], Multiply[q, Log[Add[e, Multiply[f, x]]], Power[Multiply[2, Add[Multiply[d, e], Multiply[-1, c, f]]], -1]], Multiply[-1, 3, q, Log[Add[Multiply[q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]]], Multiply[-1, Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Add[Multiply[d, e], Multiply[-1, c, f]]], -1]]]]
```

### 1.1.1.3 #72 `rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.3 #49, `OSR.Rubi.rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules025To056AndVersion4_16Rules012To049OfLinearPower` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[a., Multiply[b., x_]], Power[Add[c., Multiply[d., x_]], Multiply[1, Power[3, -1]]], Power[Add[e., Multiply[f., x_]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[2, b, d, e], Multiply[-1, b, c, f], Multiply[-1, a, d, f]], 0]}
result:     With[{Set[q, Rt[Multiply[b, Add[Multiply[b, e], Multiply[-1, a, f]], Power[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], -1]], 3]]}, Add[Multiply[-1, Log[Add[a, Multiply[b, x]]], Power[Multiply[2, q, Add[Multiply[b, c], Multiply[-1, a, d]]], -1]], Multiply[-1, Sqrt[3], Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[2, q, Power[Add[c, Multiply[d, x]], Multiply[2, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[e, Multiply[f, x]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Multiply[2, q, Add[Multiply[b, c], Multiply[-1, a, d]]], -1]], Multiply[3, Log[Add[Multiply[q, Power[Add[c, Multiply[d, x]], Multiply[2, Power[3, -1]]]], Multiply[-1, Power[Add[e, Multiply[f, x]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[4, q, Add[Multiply[b, c], Multiply[-1, a, d]]], -1]]]]
```
