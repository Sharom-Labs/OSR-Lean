# Chapter04.Section04_01_10.ProofsRules013To018OfLinearPowerAndSinPower: 4.1.10 (c+d x)^m (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_10/ProofsRules013To018OfLinearPowerAndSinPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.10 #28 `rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting_holds_complex_integer_exponents`, `rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.10 #17, `OSR.Rubi.rubi04_03_10Rule017LinearPowerOverLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_10.ProofsExponentialForm` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[k., Pi], Multiply[f., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], IntegerQ[Multiply[2, k]], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IGtQ[m, 0]}
result:     Star[2, Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[E, Multiply[ImaginaryI, Pi, Add[k, Multiply[-1, 1, Power[2, -1]]]]], Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]], Power[Add[b, Multiply[2, a, Power[E, Multiply[ImaginaryI, Pi, Add[k, Multiply[-1, 1, Power[2, -1]]]]], Power[E, Multiply[ImaginaryI, Add[e, Multiply[f, x]]]]], Multiply[-1, b, Power[E, Multiply[2, ImaginaryI, k, Pi]], Power[E, Multiply[2, ImaginaryI, Add[e, Multiply[f, x]]]]]], -1]], x]]
```

### 4.1.10 #27 `rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting` (hard)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting_holds_complex_integer_exponents`, `rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.10 #17, `OSR.Rubi.rubi04_03_10Rule017LinearPowerOverLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_10.ProofsExponentialForm` (similarity 0.82).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[k., Pi], Multiply[f., Complex[0, fz_], x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, fz}, x], IntegerQ[Multiply[2, k]], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IGtQ[m, 0]}
result:     Star[2, Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[E, Multiply[-1, ImaginaryI, Pi, Add[k, Multiply[-1, 1, Power[2, -1]]]]], Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]], Power[Add[b, Multiply[2, a, Power[E, Multiply[-1, ImaginaryI, Pi, Add[k, Multiply[-1, 1, Power[2, -1]]]]], Power[E, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]], Multiply[-1, b, Power[E, Multiply[-2, ImaginaryI, k, Pi]], Power[E, Multiply[2, Add[Multiply[-1, ImaginaryI, e], Multiply[f, fz, x]]]]]], -1]], x]]
```
