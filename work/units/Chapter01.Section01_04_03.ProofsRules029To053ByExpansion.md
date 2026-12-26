# Chapter01.Section01_04_03.ProofsRules029To053ByExpansion: 1.4.3 Miscellaneous algebraic functions

File: `OSR/Rubi/Chapter01/Section01_04_03/ProofsRules029To053ByExpansion.lean`. Claimed by: dtj2000.
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.4.3 #52 `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.4.3 #52, `OSR.Rubi.rubi01_04_03Rule052LinearOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicBinomialLinearFractions` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[e_, Multiply[f., x_]], Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Multiply[d, e], Multiply[c, f]], 0], EqQ[Add[Multiply[2, b, Power[c, 3]], Multiply[-1, a, Power[d, 3]]], 0]}
result:     Add[Multiply[Sqrt[3], f, Atan[Multiply[Add[1, Multiply[2, Rt[b, 3], Add[Multiply[2, c], Multiply[d, x]], Power[Multiply[d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Rt[b, 3], d], -1]], Multiply[f, Log[Add[c, Multiply[d, x]]], Power[Multiply[Rt[b, 3], d], -1]], Multiply[-1, 3, f, Log[Add[Multiply[Rt[b, 3], Add[Multiply[2, c], Multiply[d, x]]], Multiply[-1, d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Rt[b, 3], d], -1]]]
```

### 1.4.3 #50 `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_complex_integer_exponents`, `rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.4.3 #50, `OSR.Rubi.rubi01_04_03Rule050OneOverProductOfLinearAndCubeRootOfCubicBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_04_03.ProofsCubicBinomialLinearFractions` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[c_, Multiply[d., x_]], Power[Add[a_, Multiply[b., Power[x_, 3]]], Multiply[1, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Multiply[b, Power[c, 3]], Multiply[a, Power[d, 3]]], 0]}
result:     Add[Multiply[Sqrt[3], Atan[Multiply[Add[1, Multiply[-1, Power[2, Multiply[1, Power[3, -1]]], Rt[b, 3], Add[c, Multiply[-1, d, x]], Power[Multiply[d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]], -1]]], Power[Sqrt[3], -1]]], Power[Multiply[Power[2, Multiply[4, Power[3, -1]]], Rt[b, 3], c], -1]], Multiply[Log[Multiply[Power[Add[c, Multiply[d, x]], 2], Add[c, Multiply[-1, d, x]]]], Power[Multiply[Power[2, Multiply[7, Power[3, -1]]], Rt[b, 3], c], -1]], Multiply[-1, 3, Log[Add[Multiply[Rt[b, 3], Add[c, Multiply[-1, d, x]]], Multiply[Power[2, Multiply[2, Power[3, -1]]], d, Power[Add[a, Multiply[b, Power[x, 3]]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[Power[2, Multiply[7, Power[3, -1]]], Rt[b, 3], c], -1]]]
```
