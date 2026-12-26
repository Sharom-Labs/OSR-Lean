# Chapter04.Section04_05_02_02.ProofsCosecantPowerRootComplex: 4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_02/ProofsCosecantPowerRootComplex.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.2.2 #4 `rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm_holds_real_integer_exponents`, `rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Closest proved rule: 4.5.2.2 #4, `OSR.Rubi.rubi04_05_02_02Rule004CscTimesPowerOfLinearInCscTimesSqrtOfLinearInCscClosedForm_holds_complex` in `OSR.Rubi.Chapter04.Section04_05_02_02.ProofsCosecantPowerRootComplex` (similarity 1.0).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[csc[Add[e., Multiply[f., x_]]], Power[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]], m.], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Multiply[b, c], Multiply[a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], NeQ[m, Multiply[-1, Power[2, -1]]]}
result:     Multiply[2, a, c, Cot[Add[e, Multiply[f, x]]], Power[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]], m], Power[Multiply[b, f, Add[Multiply[2, m], 1], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]]], -1]]
```
