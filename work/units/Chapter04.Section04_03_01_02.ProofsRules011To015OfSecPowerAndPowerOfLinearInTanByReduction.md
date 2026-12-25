# Chapter04.Section04_03_01_02.ProofsRules011To015OfSecPowerAndPowerOfLinearInTanByReduction: 4.3.1.2 (d sec)^m (a+b tan)^n

File: `OSR/Rubi/Chapter04/Section04_03_01_02/ProofsRules011To015OfSecPowerAndPowerOfLinearInTanByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.3.1.2 #27 `rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_real_integer_exponents`, `rubi04_03_01_02Rule027SecPowerTimesPowerOfLinearInTanExpansion_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 2 residual integral(s).
- Closest proved rule: 4.3.1.2 #9, `OSR.Rubi.rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules001To026OfSecPowerAndPowerOfLinearInTan` (similarity 0.78).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[sec[Add[e., Multiply[f., x_]]], m.], Power[Add[a_, Multiply[b., tan[Add[e., Multiply[f., x_]]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x], NeQ[Add[Power[a, 2], Power[b, 2]], 0], IntegerQ[Multiply[Add[m, Multiply[-1, 1]], Power[2, -1]]], IGtQ[n, 0]}
result:     Module[{k}, Add[Int[Multiply[Power[Sec[Add[e, Multiply[f, x]]], m], Sum[Multiply[Binomial[n, Multiply[2, k]], Power[a, Add[n, Multiply[-1, 2, k]]], Power[b, Multiply[2, k]], Power[Tan[Add[e, Multiply[f, x]]], Multiply[2, k]]], {k, 0, Multiply[n, Power[2, -1]]}]], x], Int[Multiply[Power[Sec[Add[e, Multiply[f, x]]], m], Tan[Add[e, Multiply[f, x]]], Sum[Multiply[Binomial[n, Add[Multiply[2, k], 1]], Power[a, Add[n, Multiply[-1, 2, k], Multiply[-1, 1]]], Power[b, Add[Multiply[2, k], 1]], Power[Tan[Add[e, Multiply[f, x]]], Multiply[2, k]]], {k, 0, Multiply[Add[n, Multiply[-1, 1]], Power[2, -1]]}]], x]]]
```
