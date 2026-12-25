# Chapter04.Section04_01_02_02.ProofsRules026To050OfPowerOfLinearInSinAndCosPower: 4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_02/ProofsRules026To050OfPowerOfLinearInSinAndCosPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.2 #36 `rubi04_01_02_02Rule036CosPowerTimesPowerOfLinearInSinTimesLinearInSinSubstitution` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_02Rule036CosPowerTimesPowerOfLinearInSinTimesLinearInSinSubstitution_holds_complex_integer_exponents`, `rubi04_01_02_02Rule036CosPowerTimesPowerOfLinearInSinTimesLinearInSinSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.2.2 #36, `OSR.Rubi.rubi04_01_02_02Rule036CosPowerTimesPowerOfLinearInSinTimesLinearInSinSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules026To050OfPowerOfLinearInSinAndCosPower` (similarity 1.0).
- Finding: independence: g is not in the v0.1 FreeQ list, but RUBI's numeric conditions on it only hold for numbers, so the v1 rule declares it independent of x.

```
pattern:    Int[Multiply[Power[Multiply[g., cos[Add[e., Multiply[f., x_]]]], p_], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m, p}, x], NeQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Star[Multiply[c, g, Power[Multiply[g, Cos[Add[e, Multiply[f, x]]]], Add[p, Multiply[-1, 1]]], Power[Multiply[f, Power[Add[1, Sin[Add[e, Multiply[f, x]]]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]], Power[Add[1, Multiply[-1, Sin[Add[e, Multiply[f, x]]]]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]]], -1]], Subst[Int[Multiply[Power[Add[1, Multiply[d, Power[c, -1], x]], Multiply[Add[p, 1], Power[2, -1]]], Power[Add[1, Multiply[-1, d, Power[c, -1], x]], Multiply[Add[p, Multiply[-1, 1]], Power[2, -1]]], Power[Add[a, Multiply[b, x]], m]], x], x, Sin[Add[e, Multiply[f, x]]]]]
```
