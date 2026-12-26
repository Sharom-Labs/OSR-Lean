# Chapter01.Section01_01_01_02.ProofsRules030To051AndVersion4_16Rules002To004: 1.1.1.2 (a+b x)^m (c+d x)^n

File: `OSR/Rubi/Chapter01/Section01_01_01_02/ProofsRules030To051AndVersion4_16Rules002To004.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.1.2 #39 `rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_complex_integer_exponents`, `rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 1.1.1.2 #39, `OSR.Rubi.rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_02.ProofsCubeRootQuotients` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Power[Add[a., Multiply[b., x_]], Multiply[1, Power[3, -1]]], Power[Add[c., Multiply[d., x_]], Multiply[2, Power[3, -1]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], PosQ[Multiply[d, Power[b, -1]]]}
result:     With[{Set[q, Rt[Multiply[d, Power[b, -1]], 3]]}, Add[Multiply[-1, Sqrt[3], q, Power[d, -1], Atan[Add[Multiply[2, q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Multiply[Sqrt[3], Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]]], -1]], Multiply[1, Power[Sqrt[3], -1]]]]], Multiply[-1, q, Power[Multiply[2, d], -1], Log[Add[c, Multiply[d, x]]]], Multiply[-1, 3, q, Power[Multiply[2, d], -1], Log[Add[Multiply[q, Power[Add[a, Multiply[b, x]], Multiply[1, Power[3, -1]]], Power[Power[Add[c, Multiply[d, x]], Multiply[1, Power[3, -1]]], -1]], Multiply[-1, 1]]]]]]
```
