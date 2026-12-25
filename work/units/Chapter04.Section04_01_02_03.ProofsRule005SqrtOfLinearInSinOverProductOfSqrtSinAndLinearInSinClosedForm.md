# Chapter04.Section04_01_02_03.ProofsRule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm: 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_03/ProofsRule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.3 #5 `rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm_holds_complex_integer_exponents`, `rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 4.1.2.3 #5, `OSR.Rubi.rubi04_01_02_03Rule005SqrtOfLinearInSinOverProductOfSqrtSinAndLinearInSinClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules004To005OfProductOfSqrtSinAndLinearInSinAndSqrtOfLinearInSinInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Power[Multiply[Sqrt[Multiply[g., sin[Add[e., Multiply[f., x_]]]]], Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Multiply[-1, Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Multiply[d, Sin[Add[e, Multiply[f, x]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], -1]]], Power[Multiply[d, f, Sqrt[Multiply[g, Sin[Add[e, Multiply[f, x]]]]], Sqrt[Multiply[Power[c, 2], Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Add[Multiply[a, c], Multiply[b, d]], Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], -1]]]], -1], EllipticE[Asin[Multiply[c, Cos[Add[e, Multiply[f, x]]], Power[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]], -1]]], Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Power[Add[Multiply[b, c], Multiply[a, d]], -1]]]]
```
