# Chapter01.Section01_01_03_06.ProofsRule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution: 1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r

File: `OSR/Rubi/Chapter01/Section01_01_03_06/ProofsRule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.6 #38 `rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution_holds_complex_integer_exponents`, `rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p, q, r): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.6 #38, `OSR.Rubi.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[a., Multiply[b., Power[v_, n_]]], p.], Power[Add[c., Multiply[d., Power[v_, n_]]], q.], Power[Add[e_, Multiply[f., Power[v_, n_]]], r.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m, n, p, q, r}, x], LinearPairQ[u, v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[a, Multiply[b, Power[x, n]]], p], Power[Add[c, Multiply[d, Power[x, n]]], q], Power[Add[e, Multiply[f, Power[x, n]]], r]], x], x, v]]
```
