# Chapter01.Section01_01_03_02.ProofsRules041To050OfXPowerAndBinomialByExpansion: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsRules041To050OfXPowerAndBinomialByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

3 open rules, easiest first.
### 1.1.3.2 #2 `rubi01_01_03_02Rule002XPowerOverBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule002XPowerOverBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_02Rule002XPowerOverBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.1.3.2 #3, `OSR.Rubi.rubi01_01_03_02Rule003XPowerTimesBinomialPowerClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules001To025OfXPower` (similarity 0.81).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, m, n}, x], EqQ[m, Add[n, Multiply[-1, 1]]]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Power[x, n]]], x]], Power[Multiply[b, n], -1]]
```

### 1.1.3.2 #95 `rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution_holds_real_integer_exponents`, `rubi01_01_03_02Rule095XPowerTimesBinomialPowerSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.2 #107, `OSR.Rubi.rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsQuotientByRoot` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, m, n, p}, x], IntegerQ[Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]]]], LtQ[-1, p, 0]}
result:     With[{Set[k, Denominator[p]]}, Star[Multiply[k, Power[a, Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]]]], Power[n, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Simplify[Multiply[Add[m, 1], Power[n, -1]]]], Multiply[-1, 1]]], Power[Power[Add[1, Multiply[-1, b, Power[x, k]]], Add[p, Simplify[Multiply[Add[m, 1], Power[n, -1]]], 1]], -1]], x], x, Multiply[Power[x, Multiply[n, Power[k, -1]]], Power[Power[Add[a, Multiply[b, Power[x, n]]], Multiply[1, Power[k, -1]]], -1]]]]]
```

### 1.1.3.2 #96 `rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution_holds_real_integer_exponents`, `rubi01_01_03_02Rule096XPowerTimesTwoBinomialPowersSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.2 #108, `OSR.Rubi.rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsQuotientByRoot` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a1, b1, a2, b2, m, n, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IntegerQ[Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]]], LtQ[-1, p, 0]}
result:     With[{Set[k, Denominator[p]]}, Star[Multiply[k, Power[Multiply[a1, a2], Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]]], Power[Multiply[2, n], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[k, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]]], Multiply[-1, 1]]], Power[Power[Add[1, Multiply[-1, b1, b2, Power[x, k]]], Add[p, Simplify[Multiply[Add[m, 1], Power[Multiply[2, n], -1]]], 1]], -1]], x], x, Multiply[Power[x, Multiply[2, n, Power[k, -1]]], Power[Multiply[Power[Add[a1, Multiply[b1, Power[x, n]]], Multiply[1, Power[k, -1]]], Power[Add[a2, Multiply[b2, Power[x, n]]], Multiply[1, Power[k, -1]]]], -1]]]]]
```
