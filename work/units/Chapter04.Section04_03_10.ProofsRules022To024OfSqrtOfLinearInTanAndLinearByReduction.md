# Chapter04.Section04_03_10.ProofsRules022To024OfSqrtOfLinearInTanAndLinearByReduction: 4.3.10 (c+d x)^m (a+b tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_10/ProofsRules022To024OfSqrtOfLinearInTanAndLinearByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.3.10 #22 `rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction_holds_complex_integer_exponents`, `rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.3.3.1 #26, `OSR.Rubi.rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules007To028OfLinearInTanAndSqrtOfLinearInTanByExpansion` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[c., Multiply[d., x_]], Sqrt[Add[a., Multiply[b., tan[Add[e., Multiply[f., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Power[a, 2], Power[b, 2]], 0]}
result:     Add[Multiply[-1, ImaginaryI, Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2], Add[c, Multiply[d, x]], Power[f, -1], Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2], -1]]]], Multiply[ImaginaryI, Rt[Add[a, Multiply[ImaginaryI, b]], 2], Add[c, Multiply[d, x]], Power[f, -1], Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[ImaginaryI, b]], 2], -1]]]], Star[Multiply[ImaginaryI, d, Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2], Power[f, -1]], Int[Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2], -1]]], x]], Multiply[-1, Star[Multiply[ImaginaryI, d, Rt[Add[a, Multiply[ImaginaryI, b]], 2], Power[f, -1]], Int[Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[ImaginaryI, b]], 2], -1]]], x]]]]
```

### 4.3.10 #24 `rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction_holds_complex_integer_exponents`, `rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.3.3.1 #26, `OSR.Rubi.rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_real` in `OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules007To028OfLinearInTanAndSqrtOfLinearInTanByExpansion` (similarity 0.72).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Add[c., Multiply[d., x_]], Power[Sqrt[Add[a., Multiply[b., tan[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Power[a, 2], Power[b, 2]], 0]}
result:     Add[Multiply[-1, ImaginaryI, Add[c, Multiply[d, x]], Power[Multiply[f, Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2]], -1], Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2], -1]]]], Multiply[ImaginaryI, Add[c, Multiply[d, x]], Power[Multiply[f, Rt[Add[a, Multiply[ImaginaryI, b]], 2]], -1], Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[ImaginaryI, b]], 2], -1]]]], Star[Multiply[ImaginaryI, d, Power[Multiply[f, Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2]], -1]], Int[Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[-1, ImaginaryI, b]], 2], -1]]], x]], Multiply[-1, Star[Multiply[ImaginaryI, d, Power[Multiply[f, Rt[Add[a, Multiply[ImaginaryI, b]], 2]], -1]], Int[Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Rt[Add[a, Multiply[ImaginaryI, b]], 2], -1]]], x]]]]
```
