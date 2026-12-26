# Chapter04.Section04_05_02_02.ProofsRules027To044ByExpansion: 4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_02/ProofsRules027To044ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.5.2.2 #40 `rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex_integer_exponents`, `rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.2 #40, `OSR.Rubi.rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules027To044ByExpansion` (similarity 1.0).
- Finding: independence: m is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, n, p}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[m, n, p], 0], IntegerQ[m]}
result:     Star[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], Add[m, p]], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[Power[g, m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], x]]
```

### 4.5.2.2 #41 `rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex_integer_exponents`, `rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.2 #41, `OSR.Rubi.rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsRules027To044ByExpansion` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[g., csc[Add[e., Multiply[f., x_]]]], p.], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Power[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[m, n, p], 0], Not[IntegerQ[m]]}
result:     Star[Multiply[Power[Multiply[g, Csc[Add[e, Multiply[f, x]]]], p], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]], n], Power[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], -1]], Int[Multiply[Power[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]], m], Power[Add[d, Multiply[c, Sin[Add[e, Multiply[f, x]]]]], n]], x]]
```
