# Chapter04.Section04_05_10.ProofsRules001To004OfLinearPowerAndCscByReduction: 4.5.10 (c+d x)^m (a+b sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_10/ProofsRules001To004OfLinearPowerAndCscByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 4.5.10 #4 `rubi04_05_10Rule004LinearPowerTimesCscReduction` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_10Rule004LinearPowerTimesCscReduction_holds_complex_integer_exponents`, `rubi04_05_10Rule004LinearPowerTimesCscReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.5.10 #8, `OSR.Rubi.rubi04_05_10Rule008LinearTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_10.ProofsRules005To016OfLinearPower` (similarity 0.81).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], csc[Add[e., Multiply[f., x_]]]], x_symbol]
conditions: {FreeQ[{c, d, e, f}, x], IGtQ[m, 0]}
result:     Add[Multiply[-2, Power[Add[c, Multiply[d, x]], m], Atanh[Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]], Power[f, -1]], Multiply[-1, Star[Multiply[d, m, Power[f, -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[-1, Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]]]]], x]]], Star[Multiply[d, m, Power[f, -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]]]], x]]]
```

### 4.5.10 #3 `rubi04_05_10Rule003LinearPowerTimesCscReduction` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_10Rule003LinearPowerTimesCscReduction_holds_complex_integer_exponents`, `rubi04_05_10Rule003LinearPowerTimesCscReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.5.10 #6, `OSR.Rubi.rubi04_05_10Rule006LinearTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_10.ProofsRules005To016OfLinearPower` (similarity 0.77).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], csc[Add[e., Multiply[f., Complex[0, fz_], x_]]]], x_symbol]
conditions: {FreeQ[{c, d, e, f, fz}, x], IGtQ[m, 0]}
result:     Add[Multiply[-2, Power[Add[c, Multiply[d, x]], m], Atanh[Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]], Power[Multiply[f, fz, ImaginaryI], -1]], Multiply[-1, Star[Multiply[d, m, Power[Multiply[f, fz, ImaginaryI], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[-1, Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]]]]], x]]], Star[Multiply[d, m, Power[Multiply[f, fz, ImaginaryI], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]]]], x]]]
```

### 4.5.10 #2 `rubi04_05_10Rule002LinearPowerTimesCscReduction` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_10Rule002LinearPowerTimesCscReduction_holds_complex_integer_exponents`, `rubi04_05_10Rule002LinearPowerTimesCscReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.5.10 #6, `OSR.Rubi.rubi04_05_10Rule006LinearTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_10.ProofsRules005To016OfLinearPower` (similarity 0.79).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], csc[Add[e., Multiply[k., Pi], Multiply[f., x_]]]], x_symbol]
conditions: {FreeQ[{c, d, e, f}, x], IntegerQ[Multiply[2, k]], IGtQ[m, 0]}
result:     Add[Multiply[-2, Power[Add[c, Multiply[d, x]], m], Atanh[Multiply[Power[E, Multiply[ImaginaryI, k, Pi]], Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]]], Power[f, -1]], Multiply[-1, Star[Multiply[d, m, Power[f, -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[-1, Power[E, Multiply[ImaginaryI, k, Pi]], Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]]]]], x]]], Star[Multiply[d, m, Power[f, -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[Power[E, Multiply[ImaginaryI, k, Pi]], Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]]]]], x]]]
```

### 4.5.10 #1 `rubi04_05_10Rule001LinearPowerTimesCscReduction` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_10Rule001LinearPowerTimesCscReduction_holds_complex_integer_exponents`, `rubi04_05_10Rule001LinearPowerTimesCscReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 4.5.10 #6, `OSR.Rubi.rubi04_05_10Rule006LinearTimesCscPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_10.ProofsRules005To016OfLinearPower` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], csc[Add[e., Multiply[k., Pi], Multiply[f., Complex[0, fz_], x_]]]], x_symbol]
conditions: {FreeQ[{c, d, e, f, fz}, x], IntegerQ[Multiply[2, k]], IGtQ[m, 0]}
result:     Add[Multiply[-2, Power[Add[c, Multiply[d, x]], m], Atanh[Multiply[Power[E, Multiply[-1, ImaginaryI, k, Pi]], Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]]], Power[Multiply[f, fz, ImaginaryI], -1]], Multiply[-1, Star[Multiply[d, m, Power[Multiply[f, fz, ImaginaryI], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[-1, Power[E, Multiply[-1, ImaginaryI, k, Pi]], Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]]]]], x]]], Star[Multiply[d, m, Power[Multiply[f, fz, ImaginaryI], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], Add[m, Multiply[-1, 1]]], Log[Add[1, Multiply[Power[E, Multiply[-1, ImaginaryI, k, Pi]], Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]]]]], x]]]
```
