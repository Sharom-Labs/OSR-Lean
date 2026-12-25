# Chapter04.Section04_05_01_02.ProofsRules052To076ByReduction: 4.5.1.2 (d sec)^n (a+b sec)^m

File: `OSR/Rubi/Chapter04/Section04_05_01_02/ProofsRules052To076ByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.5.1.2 #71 `rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting_holds_real_integer_exponents`, `rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.2 #63, `OSR.Rubi.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules012To069` (similarity 0.92).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Power[Sqrt[Multiply[d., csc[Add[e., Multiply[f., x_]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Power[Multiply[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]]], -1]], Int[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], x]]
```

### 4.5.1.2 #73 `rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting_holds_real_integer_exponents`, `rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.2 #63, `OSR.Rubi.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules012To069` (similarity 0.93).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Multiply[d., csc[Add[e., Multiply[f., x_]]]]], Power[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0]}
result:     Star[Multiply[Sqrt[Multiply[d, Csc[Add[e, Multiply[f, x]]]]], Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], -1]], Int[Multiply[1, Power[Sqrt[Add[b, Multiply[a, Sin[Add[e, Multiply[f, x]]]]]], -1]], x]]
```
