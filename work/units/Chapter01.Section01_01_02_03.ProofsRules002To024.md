# Chapter01.Section01_01_02_03.ProofsRules002To024: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRules002To024.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.3 #25 `rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.2.3 #25, `OSR.Rubi.rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsCubeRootQuadratics` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a_, Multiply[b., Power[x_, 2]]], Multiply[1, Power[3, -1]]], Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Multiply[b, c], Multiply[3, a, d]], 0], PosQ[Multiply[b, Power[a, -1]]]}
result:     With[{Set[q, Rt[Multiply[b, Power[a, -1]], 2]]}, Add[Multiply[q, Atanh[Multiply[Sqrt[3], Power[Multiply[q, x], -1]]], Power[Multiply[2, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], Power[a, Multiply[1, Power[3, -1]]], d], -1]], Multiply[q, Atanh[Multiply[Sqrt[3], Add[Power[a, Multiply[1, Power[3, -1]]], Multiply[-1, Power[2, Multiply[1, Power[3, -1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], Power[Multiply[Power[a, Multiply[1, Power[3, -1]]], q, x], -1]]], Power[Multiply[2, Power[2, Multiply[2, Power[3, -1]]], Sqrt[3], Power[a, Multiply[1, Power[3, -1]]], d], -1]], Multiply[q, Atan[Multiply[q, x]], Power[Multiply[6, Power[2, Multiply[2, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], d], -1]], Multiply[-1, q, Atan[Multiply[Power[a, Multiply[1, Power[3, -1]]], q, x, Power[Add[Power[a, Multiply[1, Power[3, -1]]], Multiply[Power[2, Multiply[1, Power[3, -1]]], Power[Add[a, Multiply[b, Power[x, 2]]], Multiply[1, Power[3, -1]]]]], -1]]], Power[Multiply[2, Power[2, Multiply[2, Power[3, -1]]], Power[a, Multiply[1, Power[3, -1]]], d], -1]]]]
```
