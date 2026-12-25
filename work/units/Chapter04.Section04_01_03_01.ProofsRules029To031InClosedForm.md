# Chapter04.Section04_01_03_01.ProofsRules029To031InClosedForm: 4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin)

File: `OSR/Rubi/Chapter04/Section04_01_03_01/ProofsRules029To031InClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.3.1 #29 `rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm_holds_complex_integer_exponents`, `rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 4.1.3.1 #29, `OSR.Rubi.rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules029To031InClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Power[Multiply[b., sin[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
conditions: {FreeQ[{b, c, d, e, f, A, B}, x], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], EqQ[A, B], PosQ[Multiply[Add[c, d], Power[b, -1]]]}
result:     Multiply[-2, A, Add[c, Multiply[-1, d]], Tan[Add[e, Multiply[f, x]]], Power[Multiply[f, b, Power[c, 2]], -1], Rt[Multiply[Add[c, d], Power[b, -1]], 2], Sqrt[Multiply[c, Add[1, Csc[Add[e, Multiply[f, x]]]], Power[Add[c, Multiply[-1, d]], -1]]], Sqrt[Multiply[c, Add[1, Multiply[-1, Csc[Add[e, Multiply[f, x]]]]], Power[Add[c, d], -1]]], EllipticE[Asin[Multiply[Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Multiply[b, Sin[Add[e, Multiply[f, x]]]]], -1], Power[Rt[Multiply[Add[c, d], Power[b, -1]], 2], -1]]], Multiply[-1, Add[c, d], Power[Add[c, Multiply[-1, d]], -1]]]]
```

### 4.1.3.1 #31 `rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm_holds_complex_integer_exponents`, `rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 4.1.3.1 #31, `OSR.Rubi.rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules029To031InClosedFormPart2` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[A_, Multiply[B., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], Multiply[3, Power[2, -1]]], Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, A, B}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0], EqQ[A, B], PosQ[Multiply[Add[a, b], Power[Add[c, d], -1]]]}
result:     Multiply[-2, A, Add[c, Multiply[-1, d]], Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[f, Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], Rt[Multiply[Add[a, b], Power[Add[c, d], -1]], 2], Cos[Add[e, Multiply[f, x]]]], -1], Sqrt[Multiply[Add[Multiply[b, c], Multiply[-1, a, d]], Add[1, Sin[Add[e, Multiply[f, x]]]], Power[Multiply[Add[c, Multiply[-1, d]], Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]]], Sqrt[Multiply[-1, Add[Multiply[b, c], Multiply[-1, a, d]], Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Power[Multiply[Add[c, d], Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]]], EllipticE[Asin[Multiply[Rt[Multiply[Add[a, b], Power[Add[c, d], -1]], 2], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], -1]]], Multiply[Add[a, Multiply[-1, b]], Add[c, d], Power[Multiply[Add[a, b], Add[c, Multiply[-1, d]]], -1]]]]
```
