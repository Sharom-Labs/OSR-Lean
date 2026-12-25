# Chapter01.Section01_02_01_02.ProofsUnreleasedRules129To130AndVersion4_16Rules119To128: 1.2.1.2 (d+e x)^m (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_02/ProofsUnreleasedRules129To130AndVersion4_16Rules119To128.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.2.1.2 #134 `rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting_holds_real_integer_exponents`, `rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.2 #134, `OSR.Rubi.rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsUnreleasedRules129To130AndVersion4_16Rules119To128` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d., Multiply[e., x_]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, b, c, d, e], Multiply[-1, 2, Power[b, 2], Power[e, 2]], Multiply[9, a, c, Power[e, 2]]], 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Multiply[Power[Add[b, q, Multiply[2, c, x]], Multiply[1, Power[3, -1]]], Power[Add[b, Multiply[-1, q], Multiply[2, c, x]], Multiply[1, Power[3, -1]]], Power[Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]], -1], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, x]], Power[Add[b, q, Multiply[2, c, x]], Multiply[1, Power[3, -1]]], Power[Add[b, Multiply[-1, q], Multiply[2, c, x]], Multiply[1, Power[3, -1]]]], -1]], x]]]
```

### 1.2.1.2 #131 `rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_02_01_02UnreleasedRule131OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.2 #134, `OSR.Rubi.rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsUnreleasedRules129To130AndVersion4_16Rules119To128` (similarity 0.82).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d., Multiply[e., x_]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, b, c, d, e], Multiply[Power[b, 2], Power[e, 2]], Multiply[-1, 3, a, c, Power[e, 2]]], 0], PosQ[Multiply[c, Power[e, 2], Add[Multiply[2, c, d], Multiply[-1, b, e]]]]}
result:     With[{Set[q, Rt[Multiply[3, c, Power[e, 2], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 3]]}, Add[Multiply[-1, Sqrt[3], c, e, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[2, Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Multiply[Sqrt[3], q, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Power[q, 2], -1]], Multiply[-1, 3, c, e, Log[Add[d, Multiply[e, x]]], Power[Multiply[2, Power[q, 2]], -1]], Multiply[3, c, e, Log[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x], Multiply[-1, q, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Power[q, 2]], -1]]]]
```

### 1.2.1.2 #133 `rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_02_01_02UnreleasedRule133OneOverProductOfLinearAndCubeRootOfQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.2 #134, `OSR.Rubi.rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter01.Section01_02_01_02.ProofsUnreleasedRules129To130AndVersion4_16Rules119To128` (similarity 0.82).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d., Multiply[e., x_]], Power[Add[a_, Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0], EqQ[Add[Multiply[Power[c, 2], Power[d, 2]], Multiply[-1, b, c, d, e], Multiply[Power[b, 2], Power[e, 2]], Multiply[-1, 3, a, c, Power[e, 2]]], 0], NegQ[Multiply[c, Power[e, 2], Add[Multiply[2, c, d], Multiply[-1, b, e]]]]}
result:     With[{Set[q, Rt[Multiply[-3, c, Power[e, 2], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 3]]}, Add[Multiply[-1, Sqrt[3], c, e, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[-1, 2, Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x]], Power[Multiply[Sqrt[3], q, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Power[q, 2], -1]], Multiply[-1, 3, c, e, Log[Add[d, Multiply[e, x]]], Power[Multiply[2, Power[q, 2]], -1]], Multiply[3, c, e, Log[Add[Multiply[c, d], Multiply[-1, b, e], Multiply[-1, c, e, x], Multiply[q, Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Power[q, 2]], -1]]]]
```
