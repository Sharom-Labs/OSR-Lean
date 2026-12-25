# Chapter04.Section04_01_00_01.ProofsRules018To019OfSinPowerAndCosPowerInClosedForm: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsRules018To019OfSinPowerAndCosPowerInClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.0.1 #19 `rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm_holds_complex_integer_exponents`, `rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 4.1.0.1 #19, `OSR.Rubi.rubi04_01_00_01Rule019SinPowerTimesCosPowerClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_01.ProofsRules018To019OfSinPowerAndCosPowerInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., cos[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, m, n}, x]}
result:     Multiply[Power[b, Add[Multiply[2, IntPart[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], 1]], Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[2, FracPart[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]], Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Add[m, 1]], Power[Multiply[a, f, Add[m, 1], Power[Power[Cos[Add[e, Multiply[f, x]]], 2], FracPart[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]], -1], Hypergeometric2F1[Multiply[Add[1, m], Power[2, -1]], Multiply[Add[1, Multiply[-1, n]], Power[2, -1]], Multiply[Add[3, m], Power[2, -1]], Power[Sin[Add[e, Multiply[f, x]]], 2]]]
```

### 4.1.0.1 #18 `rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm_holds_complex_integer_exponents`, `rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 4.1.0.1 #18, `OSR.Rubi.rubi04_01_00_01Rule018CosPowerTimesSinPowerClosedFormNondegenerate_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_01.ProofsRules018To019OfSinPowerAndCosPowerInClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., cos[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., sin[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, m, n}, x], SimplerQ[n, m]}
result:     Multiply[-1, Power[b, Add[Multiply[2, IntPart[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], 1]], Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[2, FracPart[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]], Power[Multiply[a, Cos[Add[e, Multiply[f, x]]]], Add[m, 1]], Power[Multiply[a, f, Add[m, 1], Power[Power[Sin[Add[e, Multiply[f, x]]], 2], FracPart[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]]], -1], Hypergeometric2F1[Multiply[Add[1, m], Power[2, -1]], Multiply[Add[1, Multiply[-1, n]], Power[2, -1]], Multiply[Add[3, m], Power[2, -1]], Power[Cos[Add[e, Multiply[f, x]]], 2]]]
```
