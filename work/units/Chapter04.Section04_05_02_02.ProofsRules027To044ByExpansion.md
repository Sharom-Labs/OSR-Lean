# Chapter04.Section04_05_02_02.ProofsRules027To044ByExpansion: 4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_02/ProofsRules027To044ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 4.5.2.2 #26 `rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting` (medium)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.2 #26, `OSR.Rubi.rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules027To044ByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], Multiply[3, Power[2, -1]]], Power[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[g, Sqrt[Multiply[g, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```

### 4.5.2.2 #40 `rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.2 #39, `OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules027To044ByExpansion` (similarity 0.83).
- Finding: independence: m is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[m, n, p], 0], IntegerQ[m]}
result:     Star[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Add[m, p]], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[Power[g, m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], x]]
```

### 4.5.2.2 #42 `rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.1 #41, `OSR.Rubi.rubi04_05_02_01Rule041TwoPowersOfLinearInCscRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsLocallyConstantFactor` (similarity 0.94).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[csc[Add[e., Multiply[f., x_]]], p.], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m, n}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], IntegerQ[Add[m, Multiply[-1, 1, Power[2, -1]]]], IntegerQ[Add[n, Multiply[-1, 1, Power[2, -1]]]], IntegerQ[p], LeQ[-2, Add[m, n, p], -1]}
result:     Star[Multiply[Sqrt[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n], Power[Power[Sin[Add[e, Multiply[f, x]]], Add[m, n, p]], -1]], x]]
```

### 4.5.2.2 #41 `rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.1 #42, `OSR.Rubi.rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingRealForm_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsAbsoluteValues` (similarity 0.83).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[m, n, p], 0], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], p], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], x]]
```
