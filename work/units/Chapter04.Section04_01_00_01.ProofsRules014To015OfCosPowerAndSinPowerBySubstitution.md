# Chapter04.Section04_01_00_01.ProofsRules014To015OfCosPowerAndSinPowerBySubstitution: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsRules014To015OfCosPowerAndSinPowerBySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.0.1 #14 `rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution_holds_real_integer_exponents`, `rubi04_01_00_01Rule014SinPowerTimesCosPowerSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.7 #15, `OSR.Rubi.rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_05_07.ProofsRules003To029OfPowerOfBinomialInSecBySubstitution` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., sin[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., cos[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x], EqQ[Add[m, n], 0], GtQ[m, 0], LtQ[m, 1]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[k, a, b, Power[f, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[Power[a, 2], Multiply[Power[b, 2], Power[x, Multiply[2, k]]]], -1]], x], x, Multiply[Power[Multiply[a, Sin[Add[e, Multiply[f, x]]]], Multiply[1, Power[k, -1]]], Power[Power[Multiply[b, Cos[Add[e, Multiply[f, x]]]], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 4.1.0.1 #15 `rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution_holds_real_integer_exponents`, `rubi04_01_00_01Rule015CosPowerTimesSinPowerSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.7 #15, `OSR.Rubi.rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_05_07.ProofsRules003To029OfPowerOfBinomialInSecBySubstitution` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[a., cos[Add[e., Multiply[f., x_]]]], m_], Power[Multiply[b., sin[Add[e., Multiply[f., x_]]]], n_]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x], EqQ[Add[m, n], 0], GtQ[m, 0], LtQ[m, 1]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, a, b, Power[f, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Add[m, 1]], Multiply[-1, 1]]], Power[Add[Power[a, 2], Multiply[Power[b, 2], Power[x, Multiply[2, k]]]], -1]], x], x, Multiply[Power[Multiply[a, Cos[Add[e, Multiply[f, x]]]], Multiply[1, Power[k, -1]]], Power[Power[Multiply[b, Sin[Add[e, Multiply[f, x]]]], Multiply[1, Power[k, -1]]], -1]]]]]
```
