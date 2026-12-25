# Chapter04.Section04_01_12.ProofsRules085To086OfLinearPowerBySubstitution: 4.1.12 (e x)^m (a+b sin(c+d x^n))^p

File: `OSR/Rubi/Chapter04/Section04_01_12/ProofsRules085To086OfLinearPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.12 #85 `rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real_integer_exponents`, `rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #81, `OSR.Rubi.rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsIntegerPowerSubstitution` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], m.], Power[Add[a., Multiply[b., Sin[Add[c., Multiply[d., Power[Add[e., Multiply[f., x_]], n_]]]]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], IGtQ[p, 0], IGtQ[m, 0]}
result:     Module[{Set[k, If[FractionQ[n], Denominator[n], 1]]}, Star[Multiply[k, Power[Power[f, Add[m, 1]], -1]], Subst[Int[ExpandIntegrand[Power[Add[a, Multiply[b, Sin[Add[c, Multiply[d, Power[x, Multiply[k, n]]]]]]], p], Multiply[Power[x, Add[k, Multiply[-1, 1]]], Power[Add[Multiply[f, g], Multiply[-1, e, h], Multiply[h, Power[x, k]]], m]], x], x], x, Power[Add[e, Multiply[f, x]], Multiply[1, Power[k, -1]]]]]]
```

### 4.1.12 #86 `rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real_integer_exponents`, `rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #82, `OSR.Rubi.rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsIntegerPowerSubstitution` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[g., Multiply[h., x_]], m.], Power[Add[a., Multiply[b., Cos[Add[c., Multiply[d., Power[Add[e., Multiply[f., x_]], n_]]]]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h}, x], IGtQ[p, 0], IGtQ[m, 0]}
result:     Module[{Set[k, If[FractionQ[n], Denominator[n], 1]]}, Star[Multiply[k, Power[Power[f, Add[m, 1]], -1]], Subst[Int[ExpandIntegrand[Power[Add[a, Multiply[b, Cos[Add[c, Multiply[d, Power[x, Multiply[k, n]]]]]]], p], Multiply[Power[x, Add[k, Multiply[-1, 1]]], Power[Add[Multiply[f, g], Multiply[-1, e, h], Multiply[h, Power[x, k]]], m]], x], x], x, Power[Add[e, Multiply[f, x]], Multiply[1, Power[k, -1]]]]]]
```
