# Chapter01.Section01_01_02_03.ProofsRules008To049InClosedForm: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRules008To049InClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.3 #35 `rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex_integer_exponents`, `rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 1.1.2.3 #35, `OSR.Rubi.rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules008To049InClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Power[Power[Add[c_, Multiply[d., Power[x_, 2]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], PosQ[Multiply[b, Power[a, -1]]], PosQ[Multiply[d, Power[c, -1]]]}
result:     Multiply[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Multiply[c, Rt[Multiply[d, Power[c, -1]], 2], Sqrt[Add[c, Multiply[d, Power[x, 2]]]], Sqrt[Multiply[c, Add[a, Multiply[b, Power[x, 2]]], Power[Multiply[a, Add[c, Multiply[d, Power[x, 2]]]], -1]]]], -1], EllipticE[Atan[Multiply[Rt[Multiply[d, Power[c, -1]], 2], x]], Add[1, Multiply[-1, b, c, Power[Multiply[a, d], -1]]]]]
```
