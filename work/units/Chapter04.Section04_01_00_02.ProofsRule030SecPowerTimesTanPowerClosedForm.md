# Chapter04.Section04_01_00_02.ProofsRule030SecPowerTimesTanPowerClosedForm: 4.1.0.2 (a trg)^m (b tan)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_02/ProofsRule030SecPowerTimesTanPowerClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.0.2 #30 `rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_complex_integer_exponents`, `rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions Hypergeometric2F1.
- Closest proved rule: 4.1.0.2 #30, `OSR.Rubi.rubi04_01_00_02Rule030SecPowerTimesTanPowerClosedForm_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_02.ProofsRule030SecPowerTimesTanPowerClosedForm` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., sec[Add[e., Multiply[f., x_]]]], m.], Power[Multiply[b., tan[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f, m, n}, x], Not[IntegerQ[Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]]], Not[IntegerQ[Multiply[m, Power[2, -1]]]]}
result:     Multiply[Power[Multiply[a, Sec[Add[e, Multiply[f, x]]]], m], Power[Multiply[b, Tan[Add[e, Multiply[f, x]]]], Add[n, 1]], Power[Power[Cos[Add[e, Multiply[f, x]]], 2], Multiply[Add[m, n, 1], Power[2, -1]]], Power[Multiply[b, f, Add[n, 1]], -1], Hypergeometric2F1[Multiply[Add[n, 1], Power[2, -1]], Multiply[Add[m, n, 1], Power[2, -1]], Multiply[Add[n, 3], Power[2, -1]], Power[Sin[Add[e, Multiply[f, x]]], 2]]]
```
