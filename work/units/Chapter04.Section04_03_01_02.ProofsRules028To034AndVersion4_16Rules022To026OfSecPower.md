# Chapter04.Section04_03_01_02.ProofsRules028To034AndVersion4_16Rules022To026OfSecPower: 4.3.1.2 (d sec)^m (a+b tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_01_02/ProofsRules028To034AndVersion4_16Rules022To026OfSecPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.3.1.2 #22 `rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm_holds_complex_integer_exponents`, `rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.3.1.2 #22, `OSR.Rubi.rubi04_03_01_02Version4_16Rule022SquareOfLinearInTanOverSecClosedForm_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules028To034AndVersion4_16Rules022To026OfSecPower` (similarity 1.0).
- Finding: conditions: RUBI's NeQ[Add[Power[a, 2], Power[b, 2]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], 2], Power[sec[Add[e., Multiply[f., x_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x], NeQ[Add[Power[a, 2], Power[b, 2]], 0]}
result:     Add[Multiply[Power[b, 2], Atanh[Sin[Add[e, Multiply[f, x]]]], Power[f, -1]], Multiply[-1, 2, a, b, Cos[Add[e, Multiply[f, x]]], Power[f, -1]], Multiply[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], Sin[Add[e, Multiply[f, x]]], Power[f, -1]]]
```
