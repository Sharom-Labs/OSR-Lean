# Chapter04.Section04_05_03_01.ProofsRule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm: 4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec)

File: `OSR/Rubi/Chapter04/Section04_05_03_01/ProofsRule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.3.1 #11 `rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm_holds_real_integer_exponents`, `rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has special functions AppellF1.
- Closest proved rule: 4.5.3.1 #25, `OSR.Rubi.rubi04_05_03_01Rule025PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_05_03_01.ProofsRules024To025OfPowerOfLinearInCscAndCscPowerAndLinearInCscByReduction` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m_], Add[A_, Multiply[B., csc[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, A, B, e, f}, x], NeQ[Add[Multiply[A, b], Multiply[-1, a, B]], 0], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Power[A, 2], Multiply[-1, Power[B, 2]]], 0], Not[IntegerQ[Multiply[2, m]]]}
result:     Multiply[2, Sqrt[2], A, Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Add[A, Multiply[-1, B, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Multiply[Add[A, Multiply[B, Csc[Add[e, Multiply[f, x]]]]], Power[A, -1]]], Power[Multiply[B, f, Cot[Add[e, Multiply[f, x]]], Power[Multiply[A, Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], Power[Add[Multiply[a, A], Multiply[b, B]], -1]], m]], -1], AppellF1[Multiply[1, Power[2, -1]], Multiply[-1, 1, Power[2, -1]], Multiply[-1, m], Multiply[3, Power[2, -1]], Multiply[Add[A, Multiply[-1, B, Csc[Add[e, Multiply[f, x]]]]], Power[Multiply[2, A], -1]], Multiply[b, Add[A, Multiply[-1, B, Csc[Add[e, Multiply[f, x]]]]], Power[Add[Multiply[A, b], Multiply[a, B]], -1]]]]
```
