# Chapter04.Section04_07_04.ProofsRules026To050OfTwoSinPowersAndCosPowerByReduction: 4.7.4 (c trig)^m (d trig)^n

File: `OSR/Rubi/Chapter04/Section04_07_04/ProofsRules026To050OfTwoSinPowersAndCosPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

4 open rules, easiest first.
### 4.7.4 #53 `rubi04_07_04Rule053CosPowerTimesSinClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_04Rule053CosPowerTimesSinClosedForm_holds_real_integer_exponents`, `rubi04_07_04Rule053CosPowerTimesSinClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.7.4 #8, `OSR.Rubi.rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_07_04.ProofsRules001To025` (similarity 0.78).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], sin[Add[c., Multiply[d., x_]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, m}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], Abs[Add[m, 2]]]}
result:     Multiply[-1, Add[m, 2], Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, 1]], Cos[Multiply[Add[m, 1], Add[a, Multiply[b, x]]]], Power[Multiply[d, e, Add[m, 1]], -1]]
```

### 4.7.4 #31 `rubi04_07_04Rule031TwoSinPowersRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_04Rule031TwoSinPowersRewriting_holds_real_integer_exponents`, `rubi04_07_04Rule031TwoSinPowersRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.4 #21, `OSR.Rubi.rubi04_07_04Rule021SinTimesSinPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_07_04.ProofsRules001To025` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., sin[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, f, g, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[Power[Cos[Add[a, Multiply[b, x]]], p], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], p]], -1]], Int[Multiply[Power[Cos[Add[a, Multiply[b, x]]], p], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, p]]], x]]
```

### 4.7.4 #30 `rubi04_07_04Rule030CosPowerTimesSinPowerRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_04Rule030CosPowerTimesSinPowerRewriting_holds_real_integer_exponents`, `rubi04_07_04Rule030CosPowerTimesSinPowerRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.4 #22, `OSR.Rubi.rubi04_07_04Rule022CosTimesSinPowerReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_07_04.ProofsRules001To025` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, g, m, p}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], p], Power[Sin[Add[a, Multiply[b, x]]], p]], -1]], Int[Multiply[Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, p]], Power[Sin[Add[a, Multiply[b, x]]], p]], x]]
```

### 4.7.4 #52 `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting_holds_real_integer_exponents`, `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.4 #34, `OSR.Rubi.rubi04_07_04Rule034CosPowerTimesTwoSinPowersClosedFormCorrected_holds_real` in `OSR.Rubi.Chapter04.Section04_07_04.ProofsReductionFormulas` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., cos[Add[a., Multiply[b., x_]]]], m.], Power[Multiply[f., sin[Add[a., Multiply[b., x_]]]], n.], Power[Multiply[g., sin[Add[c., Multiply[d., x_]]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], EqQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Multiply[d, Power[b, -1]], 2], Not[IntegerQ[p]]}
result:     Star[Multiply[Power[Multiply[g, Sin[Add[c, Multiply[d, x]]]], p], Power[Multiply[Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], p], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], p]], -1]], Int[Multiply[Power[Multiply[e, Cos[Add[a, Multiply[b, x]]]], Add[m, p]], Power[Multiply[f, Sin[Add[a, Multiply[b, x]]]], Add[n, p]]], x]]
```
