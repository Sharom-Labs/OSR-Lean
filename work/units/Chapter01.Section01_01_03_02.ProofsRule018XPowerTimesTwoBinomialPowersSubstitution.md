# Chapter01.Section01_01_03_02.ProofsRule018XPowerTimesTwoBinomialPowersSubstitution: 1.1.3.2 (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_02/ProofsRule018XPowerTimesTwoBinomialPowersSubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.2 #18 `rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution_holds_real_integer_exponents`, `rubi01_01_03_02Rule018XPowerTimesTwoBinomialPowersSubstitution_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.4 #25, `OSR.Rubi.rubi01_01_03_04Rule025XPowerTimesTwoBinomialPowersSubstitution_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsSymbolicExponents` (similarity 0.93).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Power[Add[a1_, Multiply[b1., Power[x_, n_]]], p_], Power[Add[a2_, Multiply[b2., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a1, b1, a2, b2, p}, x], EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0], IGtQ[Multiply[2, n], 0], IntegerQ[m]}
result:     With[{Set[k, GCD[Add[m, 1], Multiply[2, n]]]}, Condition[Star[Multiply[1, Power[k, -1]], Subst[Int[Multiply[Power[x, Add[Multiply[Add[m, 1], Power[k, -1]], Multiply[-1, 1]]], Power[Add[a1, Multiply[b1, Power[x, Multiply[n, Power[k, -1]]]]], p], Power[Add[a2, Multiply[b2, Power[x, Multiply[n, Power[k, -1]]]]], p]], x], x, Power[x, k]]], Unequal[k, 1]]]
```
