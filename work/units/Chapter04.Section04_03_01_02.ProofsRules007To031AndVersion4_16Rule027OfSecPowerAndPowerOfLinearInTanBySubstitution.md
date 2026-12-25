# Chapter04.Section04_03_01_02.ProofsRules007To031AndVersion4_16Rule027OfSecPowerAndPowerOfLinearInTanBySubstitution: 4.3.1.2 (d sec)^m (a+b tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_01_02/ProofsRules007To031AndVersion4_16Rule027OfSecPowerAndPowerOfLinearInTanBySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.3.1.2 #27 `rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution_holds_real_integer_exponents`, `rubi04_03_01_02Version4_16Rule027SecPowerTimesPowerOfLinearInTanSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.1.2 #30, `OSR.Rubi.rubi04_03_01_02Rule030SecPowerTimesPowerOfLinearInTanSubstitutionAwayFromBranchCuts_holds_real` in `OSR.Rubi.Chapter04.Section04_03_01_02.ProofsSquareBases` (similarity 0.99).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], m.], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, m, n}, x], NeQ[Add[Power[a, 2], Power[b, 2]], 0], Not[IntegerQ[Multiply[m, Power[2, -1]]]]}
result:     Multiply[Power[d, Multiply[2, IntPart[Multiply[m, Power[2, -1]]]]], Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[2, FracPart[Multiply[m, Power[2, -1]]]]], Power[Multiply[b, f, Power[Power[Sec[Add[e, Multiply[f, x]]], 2], FracPart[Multiply[m, Power[2, -1]]]]], -1], Subst[Int[Multiply[Power[Add[a, x], n], Power[Add[1, Multiply[Power[x, 2], Power[Power[b, 2], -1]]], Add[Multiply[m, Power[2, -1]], Multiply[-1, 1]]]], x], x, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]]
```

### 4.3.1.2 #31 `rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution_holds_real_integer_exponents`, `rubi04_03_01_02Rule031SecPowerTimesPowerOfLinearInTanSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.3.1 #18, `OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_holds_real` in `OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules001To093OfLinearInTan` (similarity 0.67).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[d., sec[Add[e., Multiply[f., x_]]]], m.], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, d, e, f, m, n}, x], NeQ[Add[Power[a, 2], Power[b, 2]], 0], Not[IntegerQ[m]], Not[IntegerQ[n]]}
result:     Star[Multiply[Power[d, Multiply[2, IntPart[Multiply[m, Power[2, -1]]]]], Power[Add[Power[a, 2], Power[b, 2]], Add[IntPart[Multiply[m, Power[2, -1]]], Multiply[-1, 1]]], Power[Multiply[d, Sec[Add[e, Multiply[f, x]]]], Multiply[2, FracPart[Multiply[m, Power[2, -1]]]]], Power[Multiply[f, Power[b, Add[Multiply[2, IntPart[Multiply[m, Power[2, -1]]]], Multiply[-1, 1]]], Power[Add[1, Multiply[-1, Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], Power[Add[a, Multiply[-1, Rt[Multiply[-1, Power[b, 2]], 2]]], -1]]], FracPart[Multiply[m, Power[2, -1]]]], Power[Add[1, Multiply[-1, Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]], Power[Add[a, Rt[Multiply[-1, Power[b, 2]], 2]], -1]]], FracPart[Multiply[m, Power[2, -1]]]]], -1]], Subst[Int[Multiply[Power[x, n], Power[Add[1, Multiply[-1, x, Power[Add[a, Multiply[-1, Rt[Multiply[-1, Power[b, 2]], 2]]], -1]]], Add[Multiply[m, Power[2, -1]], Multiply[-1, 1]]], Power[Add[1, Multiply[-1, x, Power[Add[a, Rt[Multiply[-1, Power[b, 2]], 2]], -1]]], Add[Multiply[m, Power[2, -1]], Multiply[-1, 1]]]], x], x, Add[a, Multiply[b, Tan[Add[e, Multiply[f, x]]]]]]]
```
