# Chapter04.Section04_05_01_04.ProofsRules002To024OfCotPower: 4.5.1.4 (d tan)^n (a+b sec)^m

File: `OSR/Rubi/Chapter04/Section04_05_01_04/ProofsRules002To024OfCotPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.1.4 #9 `rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution_holds_real_integer_exponents`, `rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.1.4 #1, `OSR.Rubi.rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_05_01_04.ProofsSubstitution` (similarity 0.91).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[cot[Add[c., Multiply[d., x_]]], m.], Power[Add[a_, Multiply[b., csc[Add[c., Multiply[d., x_]]]]], n.]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[Multiply[m, Power[2, -1]]], IntegerQ[Add[n, Multiply[-1, 1, Power[2, -1]]]]}
result:     Star[Multiply[-2, Power[a, Add[Multiply[m, Power[2, -1]], n, Multiply[1, Power[2, -1]]]], Power[d, -1]], Subst[Int[Multiply[Power[x, m], Power[Add[2, Multiply[a, Power[x, 2]]], Add[Multiply[m, Power[2, -1]], n, Multiply[-1, 1, Power[2, -1]]]], Power[Add[1, Multiply[a, Power[x, 2]]], -1]], x], x, Multiply[Cot[Add[c, Multiply[d, x]]], Power[Sqrt[Add[a, Multiply[b, Csc[Add[c, Multiply[d, x]]]]]], -1]]]]
```
