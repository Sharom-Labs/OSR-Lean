# Chapter01.Section01_01_01_03.ProofsRules001To025: 1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p

File: `OSR/Rubi/Chapter01/Section01_01_01_03/ProofsRules001To025.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.1.3 #21 `rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_holds_complex_integer_exponents`, `rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.3 #21, `OSR.Rubi.rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_03.ProofsCubeRootQuotients` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a., Multiply[b., x_]], Multiply[1, Power[3, -1]]], Power[Add[c., Multiply[d., x_]], Multiply[2, Power[3, -1]]], Add[e., Multiply[f., x_]]], -1]], x_]
conditions: {FreeQ[{a, b, c, d, e, f}, x]}
result:     With[{Set[q, Rt[Multiply[Add[Multiply[d, e], Multiply[-1, c, f]], Power[Add[Multiply[b, e], Multiply[-1, a, f]], -1]], 3]]}, Add[Multiply[-1, Sqrt[3], q, Atan[Add[Multiply[1, Power[Sqrt[3], -1]], Multiply[2, q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]], -1]]]], Power[Add[Multiply[d, e], Multiply[-1, c, f]], -1]], Multiply[q, Log[Add[e, Multiply[f, x]]], Power[Multiply[2, Add[Multiply[d, e], Multiply[-1, c, f]]], -1]], Multiply[-1, 3, q, Log[Add[Multiply[q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]]], Multiply[-1, Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]]]], Power[Multiply[2, Add[Multiply[d, e], Multiply[-1, c, f]]], -1]]]]
```
