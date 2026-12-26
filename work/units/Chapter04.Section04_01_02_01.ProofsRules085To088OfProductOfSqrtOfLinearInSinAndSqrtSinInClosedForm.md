# Chapter04.Section04_01_02_01.ProofsRules085To088OfProductOfSqrtOfLinearInSinAndSqrtSinInClosedForm: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules085To088OfProductOfSqrtOfLinearInSinAndSqrtSinInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.1 #85 `rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm` (hard)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm_holds_real_integer_exponents`, `rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 4.1.2.1 #85, `OSR.Rubi.rubi04_01_02_01Rule085OneOverProductOfSqrtOfLinearInSinAndSqrtSinClosedFormEllipticRatioForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsSineRootEllipticF` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Sqrt[Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], GtQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], PosQ[Multiply[Add[a, b], Power[d, -1]]], GtQ[Power[a, 2], 0]}
result:     Multiply[-2, Sqrt[Power[a, 2]], Sqrt[Multiply[-1, Power[Cot[Add[e, Multiply[f, x]]], 2]]], Power[Multiply[a, f, Sqrt[Add[Power[a, 2], Multiply[-1, Power[b, 2]]]], Cot[Add[e, Multiply[f, x]]]], -1], Rt[Multiply[Add[a, b], Power[d, -1]], 2], EllipticF[Asin[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Multiply[d, Sin[Add[e, Multiply[f, x]]]]], -1], Power[Rt[Multiply[Add[a, b], Power[d, -1]], 2], -1]]], Multiply[-1, Add[a, b], Power[Add[a, Multiply[-1, b]], -1]]]]
```
