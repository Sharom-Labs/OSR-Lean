# Chapter01.Section01_01_02_03.ProofsRules033To050ByExpansion: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRules033To050ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

5 open rules, easiest first.
### 1.1.2.3 #30 `rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #30, `OSR.Rubi.rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules033To050ByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[4, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[-1, 2, a, d]], 0], NegQ[Multiply[Power[b, 2], Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[-1, Power[b, 2], Power[a, -1]], 4]]}, Add[Multiply[b, Power[Multiply[2, Sqrt[2], a, d, q], -1], Atan[Multiply[q, x, Power[Multiply[Sqrt[2], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]], Multiply[b, Power[Multiply[2, Sqrt[2], a, d, q], -1], Atanh[Multiply[q, x, Power[Multiply[Sqrt[2], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]]]]
```

### 1.1.2.3 #29 `rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #29, `OSR.Rubi.rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules033To050ByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[4, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, c], Multiply[-1, 2, a, d]], 0], PosQ[Multiply[Power[b, 2], Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[Power[b, 2], Power[a, -1]], 4]]}, Add[Multiply[-1, b, Power[Multiply[2, a, d, q], -1], Atan[Multiply[Add[b, Multiply[Power[q, 2], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], Power[Multiply[Power[q, 3], x, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]], Multiply[-1, b, Power[Multiply[2, a, d, q], -1], Atanh[Multiply[Add[b, Multiply[-1, Power[q, 2], Sqrt[Add[a, Multiply[b, Power[x, 2]]]]]], Power[Multiply[Power[q, 3], x, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[4, -1]]]], -1]]]]]]
```

### 1.1.2.3 #27 `rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #27, `OSR.Rubi.rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsCubeRootQuadratics` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, c], Multiply[-1, 9, a, d]], 0], PosQ[Multiply[b, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[b, Power[a, -1]], 2]]}, Add[Multiply[q, Atan[Multiply[q, x, Power[3, -1]]], Power[Multiply[12, Rt[a, 3], d], -1]], Multiply[q, Atan[Multiply[Power[Add[Rt[a, 3], Multiply[-1, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], 2], Power[Multiply[3, Power[Rt[a, 3], 2], q, x], -1]]], Power[Multiply[12, Rt[a, 3], d], -1]], Multiply[-1, q, Atanh[Multiply[Sqrt[3], Add[Rt[a, 3], Multiply[-1, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], Power[Multiply[Rt[a, 3], q, x], -1]]], Power[Multiply[4, Sqrt[3], Rt[a, 3], d], -1]]]]
```

### 1.1.2.3 #28 `rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #28, `OSR.Rubi.rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsCubeRootQuadratics` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, c], Multiply[-1, 9, a, d]], 0], NegQ[Multiply[b, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[-1, b, Power[a, -1]], 2]]}, Add[Multiply[-1, q, Atanh[Multiply[q, x, Power[3, -1]]], Power[Multiply[12, Rt[a, 3], d], -1]], Multiply[q, Atanh[Multiply[Power[Add[Rt[a, 3], Multiply[-1, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], 2], Power[Multiply[3, Power[Rt[a, 3], 2], q, x], -1]]], Power[Multiply[12, Rt[a, 3], d], -1]], Multiply[-1, q, Atan[Multiply[Sqrt[3], Add[Rt[a, 3], Multiply[-1, Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], Power[Multiply[Rt[a, 3], q, x], -1]]], Power[Multiply[4, Sqrt[3], Rt[a, 3], d], -1]]]]
```

### 1.1.2.3 #26 `rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #26, `OSR.Rubi.rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsCubeRootQuadratics` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, c], Multiply[3, a, d]], 0], NegQ[Multiply[b, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[-1, b, Power[a, -1]], 2]]}, Add[Multiply[q, Atan[Multiply[Sqrt[3], Power[Multiply[q, x], -1]]], Power[Multiply[2, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], Power[a, Multiply[1, Power[3, -1]]], d], -1]], Multiply[q, Atan[Multiply[Sqrt[3], Add[Power[a, Multiply[1, Power[3, -1]]], Multiply[-1, Power[2, Multiply[1, Power[3, -1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], Power[Multiply[Power[a, Multiply[1, Power[3, -1]]], q, x], -1]]], Power[Multiply[2, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], Power[a, Multiply[1, Power[3, -1]]], d], -1]], Multiply[-1, q, Atanh[Multiply[q, x]], Power[Multiply[6, Power[2, Multiply[2, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], d], -1]], Multiply[q, Atanh[Multiply[Power[a, Multiply[1, Power[3, -1]]], q, x, Power[Add[Power[a, Multiply[1, Power[3, -1]]], Multiply[Power[2, Multiply[1, Power[3, -1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], -1]]], Power[Multiply[2, Power[2, Multiply[2, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], d], -1]]]]
```
