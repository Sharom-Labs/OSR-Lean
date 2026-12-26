# Chapter01.Section01_02_01_05.ProofsQuadraticCubeRootAbsoluteLogarithms: 1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q

File: `OSR/Rubi/Chapter01/Section01_02_01_05/ProofsQuadraticCubeRootAbsoluteLogarithms.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.1.5 #21 `rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.5 #21, `OSR.Rubi.rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteLogarithms_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsQuadraticCubeRootAbsoluteLogarithms` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g_, Multiply[h., x_]], Power[Multiply[Power[Add[a_, Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[d_, Multiply[f., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, f, g, h}, x], EqQ[Add[Multiply[c, d], Multiply[3, a, f]], 0], EqQ[Add[Multiply[c, Power[g, 2]], Multiply[9, a, Power[h, 2]]], 0], GtQ[a, 0]}
result:     Add[Multiply[Sqrt[3], h, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[-1, Power[2, Multiply[2, Power[3, -1]]], Power[Add[1, Multiply[-1, 3, h, x, Power[g, -1]]], Multiply[2, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[1, Multiply[3, h, x, Power[g, -1]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Multiply[Power[2, Multiply[2, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], f], -1]], Multiply[h, Log[Add[d, Multiply[f, Power[x, 2]]]], Power[Multiply[Power[2, Multiply[5, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], f], -1]], Multiply[-1, 3, h, Log[Add[Power[Add[1, Multiply[-1, 3, h, x, Power[g, -1]]], Multiply[2, Power[3, -1]]], Multiply[Power[2, Multiply[1, Power[3, -1]]], Power[Add[1, Multiply[3, h, x, Power[g, -1]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[Power[2, Multiply[5, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], f], -1]]]
```

### 1.2.1.5 #53 `rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_holds_complex_integer_exponents`, `rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.2.1.5 #53, `OSR.Rubi.rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedFormAbsoluteLogarithms_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_05.ProofsQuadraticCubeRootAbsoluteLogarithms` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[g., Multiply[h., x_]], Power[Multiply[Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[d., Multiply[e., x_], Multiply[f., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], EqQ[Add[Multiply[c, e], Multiply[-1, b, f]], 0], EqQ[Add[Multiply[Power[c, 2], d], Multiply[-1, f, Add[Power[b, 2], Multiply[-1, 3, a, c]]]], 0], EqQ[Add[Multiply[Power[c, 2], Power[g, 2]], Multiply[-1, b, c, g, h], Multiply[-1, 2, Power[b, 2], Power[h, 2]], Multiply[9, a, c, Power[h, 2]]], 0], GtQ[Multiply[-9, c, Power[h, 2], Power[Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], 2], -1]], 0]}
result:     With[{Set[q, Power[Multiply[-9, c, Power[h, 2], Power[Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], 2], -1]], Multiply[1, Power[3, -1]]]]}, Add[Multiply[Sqrt[3], h, q, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[-1, Power[2, Multiply[2, Power[3, -1]]], Power[Add[1, Multiply[-1, 3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[2, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[1, Multiply[3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[1, Power[3, -1]]]], -1]]]], Power[f, -1]], Multiply[h, q, Log[Add[d, Multiply[e, x], Multiply[f, Power[x, 2]]]], Power[Multiply[2, f], -1]], Multiply[-1, 3, h, q, Log[Add[Power[Add[1, Multiply[-1, 3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[2, Power[3, -1]]], Multiply[Power[2, Multiply[1, Power[3, -1]]], Power[Add[1, Multiply[3, h, Add[b, Multiply[2, c, x]], Power[Add[Multiply[2, c, g], Multiply[-1, b, h]], -1]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, f], -1]]]]
```
