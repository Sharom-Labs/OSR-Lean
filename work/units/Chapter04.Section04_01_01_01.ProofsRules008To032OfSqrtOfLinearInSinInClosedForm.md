# Chapter04.Section04_01_01_01.ProofsRules008To032OfSqrtOfLinearInSinInClosedForm: 4.1.1.1 (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_01_01/ProofsRules008To032OfSqrtOfLinearInSinInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.1.1 #8 `rubi04_01_01_01Rule008SqrtSinClosedForm` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule008SqrtSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_01Rule008SqrtSinClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticE.
- Closest proved rule: 4.1.1.1 #8, `OSR.Rubi.rubi04_01_01_01Rule008SqrtSinClosedForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules008To032OfSqrtOfLinearInSinInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Sqrt[sin[Add[c., Multiply[d., x_]]]], x_symbol]
conditions: {FreeQ[{c, d}, x]}
result:     Multiply[2, Power[d, -1], EllipticE[Multiply[1, Power[2, -1], Add[c, Multiply[-1, Pi, Power[2, -1]], Multiply[d, x]]], 2]]
```

### 4.1.1.1 #9 `rubi04_01_01_01Rule009OneOverSqrtSinClosedForm` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_real_integer_exponents`, `rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 4.1.1.1 #9, `OSR.Rubi.rubi04_01_01_01Rule009OneOverSqrtSinClosedForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules008To032OfSqrtOfLinearInSinInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[sin[Add[c., Multiply[d., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{c, d}, x]}
result:     Multiply[2, Power[d, -1], EllipticF[Multiply[1, Power[2, -1], Add[c, Multiply[-1, Pi, Power[2, -1]], Multiply[d, x]]], 2]]
```
