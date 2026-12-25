# Chapter04.Section04_01_12.ProofsRules005To067: 4.1.12 (e x)^m (a+b sin(c+d x^n))^p

File: `OSR/Rubi/Chapter04/Section04_01_12/ProofsRules005To067.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.1.12 #61 `rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real_integer_exponents`, `rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #51, `OSR.Rubi.rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.95).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a., Multiply[b., Sin[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Sin[Add[c, Multiply[d, Power[Multiply[Power[e, n], Power[x, Multiply[k, n]]], -1]]]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[e, x], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 4.1.12 #62 `rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real_integer_exponents`, `rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.12 #52, `OSR.Rubi.rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real` in `OSR.Rubi.Chapter04.Section04_01_12.ProofsRules005To067` (similarity 0.95).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m_], Power[Add[a., Multiply[b., Cos[Add[c., Multiply[d., Power[x_, n_]]]]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], IGtQ[p, 0], ILtQ[n, 0], FractionQ[m]}
result:     With[{Set[k, Denominator[m]]}, Star[Multiply[-1, k, Power[e, -1]], Subst[Int[Multiply[Power[Add[a, Multiply[b, Cos[Add[c, Multiply[d, Power[Multiply[Power[e, n], Power[x, Multiply[k, n]]], -1]]]]]], p], Power[Power[x, Add[Multiply[k, Add[m, 1]], 1]], -1]], x], x, Multiply[1, Power[Power[Multiply[e, x], Multiply[1, Power[k, -1]]], -1]]]]]
```
