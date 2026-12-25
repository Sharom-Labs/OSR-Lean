# Chapter01.Section01_01_03_02.ProofsRules083To101OfXPowerAndBinomialPowerByReduction: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsRules083To101OfXPowerAndBinomialPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.2 #97 `rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution_holds_complex_integer_exponents`, `rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.2 #97, `OSR.Rubi.rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRules083To101OfXPowerAndBinomialPowerByReduction` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, m, n, p}, x], IntegerQ[Simplify[Add[Multiply[Add[m, 1], Power[n, -1]], p]]]}
result:     Star[Multiply[Power[a, Simplify[Add[Multiply[Add[m, 1], Power[n, -1]], p]]], Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Multiply[Power[x, n], Power[Add[a, Multiply[b, Power[x, n]]], -1]], p], Power[Multiply[n, Power[x, Simplify[Add[m, Multiply[n, p]]]]], -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[n, -1]], Multiply[-1, 1]]], Power[Power[Add[1, Multiply[-1, b, x]], Add[Simplify[Add[Multiply[Add[m, 1], Power[n, -1]], p]], 1]], -1]], x], x, Multiply[Power[x, n], Power[Add[a, Multiply[b, Power[x, n]]], -1]]]]
```
