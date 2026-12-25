# Chapter04.Section04_03_10.ProofsRules005To026OfLinearPowerByReduction: 4.3.10 (c+d x)^m (a+b tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_10/ProofsRules005To026OfLinearPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 4.3.10 #15 `rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting` (easy)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex_integer_exponents`, `rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.10 #20, `OSR.Rubi.rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_10.ProofsExponentialForm` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m_], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0], ILtQ[n, 0]}
result:     Int[ExpandIntegrand[Power[Add[c, Multiply[d, x]], m], Power[Add[Multiply[1, Power[Multiply[2, a], -1]], Multiply[Power[E, Multiply[2, a, Power[b, -1], Add[e, Multiply[f, x]]]], Power[Multiply[2, a], -1]]], Multiply[-1, n]], x], x]
```

### 4.3.10 #13 `rubi04_03_10Rule013LinearPowerOverLinearInTanReduction` (easy)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_complex_integer_exponents`, `rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.10 #20, `OSR.Rubi.rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_10.ProofsExponentialForm` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m_], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0], Not[IntegerQ[m]]}
result:     Add[Multiply[Power[Add[c, Multiply[d, x]], Add[m, 1]], Power[Multiply[2, a, d, Add[m, 1]], -1]], Star[Multiply[1, Power[Multiply[2, a], -1]], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[E, Multiply[2, a, Power[b, -1], Add[e, Multiply[f, x]]]]], x]]]
```

### 4.3.10 #14 `rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting` (medium)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex_integer_exponents`, `rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: integer exponents only: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.10 #12, `OSR.Rubi.rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_10.ProofsRule012OneOverProductOfLinearAndLinearInTanReduction` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m_], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0], ILtQ[m, 0], ILtQ[n, 0]}
result:     Int[ExpandIntegrand[Power[Add[c, Multiply[d, x]], m], Power[Add[Multiply[1, Power[Multiply[2, a], -1]], Multiply[Cos[Add[Multiply[2, e], Multiply[2, f, x]]], Power[Multiply[2, a], -1]], Multiply[Sin[Add[Multiply[2, e], Multiply[2, f, x]]], Power[Multiply[2, b], -1]]], Multiply[-1, n]], x], x]
```

### 4.3.10 #21 `rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction` (medium)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction_holds_complex_integer_exponents`, `rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.10 #23, `OSR.Rubi.rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_10.ProofsRules005To026OfLinearPowerByReduction` (similarity 0.75).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Add[c., Multiply[d., x_]], Sqrt[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], EqQ[Add[Power[a, 2], Power[b, 2]], 0]}
result:     Add[Multiply[-1, Sqrt[2], b, Add[c, Multiply[d, x]], Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[2], Rt[a, 2]], -1]]], Power[Multiply[Rt[a, 2], f], -1]], Star[Multiply[Sqrt[2], b, d, Power[Multiply[Rt[a, 2], f], -1]], Int[Atanh[Multiply[Sqrt[Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[2], Rt[a, 2]], -1]]], x]]]
```
