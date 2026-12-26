# Chapter04.Section04_01_02_01.ProofsRules051To055WithPowersOfLinearInSinBySubstitution: 4.1.2.1 (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_01/ProofsRules051To055WithPowersOfLinearInSinBySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.1 #52 `rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution_holds_complex_integer_exponents`, `rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.2.1 #52, `OSR.Rubi.rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules051To055WithPowersOfLinearInSinBySubstitution` (similarity 1.0).
- Finding: excluded points: stated where cos(e + f x) ≠ 0; the rule claims nothing at the other points, and a proof also shows that they are isolated.

```
pattern:    Int[Multiply[Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], m_], Power[Multiply[d., sin[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, m, n}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], Not[IntegerQ[m]], GtQ[a, 0], GtQ[Multiply[d, Power[b, -1]], 0]}
result:     Star[Multiply[-1, b, Power[Multiply[d, Power[b, -1]], n], Cos[Add[e, Multiply[f, x]]], Power[Multiply[f, Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]]]], -1]], Subst[Int[Multiply[Power[Add[a, Multiply[-1, x]], n], Power[Add[Multiply[2, a], Multiply[-1, x]], Add[m, Multiply[-1, 1, Power[2, -1]]]], Power[Sqrt[x], -1]], x], x, Add[a, Multiply[-1, b, Sin[Add[e, Multiply[f, x]]]]]]]
```
