# Chapter04.Section04_01_02_02.ProofsRules051To074OfSinPowerAndCosPower: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsRules051To074OfSinPowerAndCosPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.2.2 #75 `rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_real_integer_exponents`, `rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.2.2 #76, `OSR.Rubi.rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsLocallyConstantFactor` (similarity 0.85).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Multiply[g., cos[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[sin[Add[e., Multiply[f., x_]]]], Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f, g}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[-4, Sqrt[2], g, Power[f, -1]], Subst[Int[Multiply[Power[x, 2], Power[Multiply[Add[Multiply[Add[a, b], Power[g, 2]], Multiply[Add[a, Multiply[-1, b]], Power[x, 4]]], Sqrt[Add[1, Multiply[-1, Power[x, 4], Power[Power[g, 2], -1]]]]], -1]], x], x, Multiply[Sqrt[Multiply[g, Cos[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[1, Sin[Add[e, Multiply[f, x]]]]], -1]]]]
```

### 4.1.2.2 #77 `rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution_holds_real_integer_exponents`, `rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.1.2.2 #72, `OSR.Rubi.rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules051To074OfSinPowerAndCosPower` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Multiply[d., sin[Add[e., Multiply[f., x_]]]]], Power[Multiply[Sqrt[cos[Add[e., Multiply[f., x_]]]], Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     With[{Set[q, Rt[Add[Multiply[-1, Power[a, 2]], Power[b, 2]], 2]]}, Add[Star[Multiply[2, Sqrt[2], d, Add[b, q], Power[Multiply[f, q], -1]], Subst[Int[Multiply[1, Power[Multiply[Add[Multiply[d, Add[b, q]], Multiply[a, Power[x, 2]]], Sqrt[Add[1, Multiply[-1, Power[x, 4], Power[Power[d, 2], -1]]]]], -1]], x], x, Multiply[Sqrt[Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[1, Cos[Add[e, Multiply[f, x]]]]], -1]]]], Multiply[-1, Star[Multiply[2, Sqrt[2], d, Add[b, Multiply[-1, q]], Power[Multiply[f, q], -1]], Subst[Int[Multiply[1, Power[Multiply[Add[Multiply[d, Add[b, Multiply[-1, q]]], Multiply[a, Power[x, 2]]], Sqrt[Add[1, Multiply[-1, Power[x, 4], Power[Power[d, 2], -1]]]]], -1]], x], x, Multiply[Sqrt[Multiply[d, Sin[Add[e, Multiply[f, x]]]]], Power[Sqrt[Add[1, Cos[Add[e, Multiply[f, x]]]]], -1]]]]]]]
```
