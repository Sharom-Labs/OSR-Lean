# Chapter01.Section01_02_03_04.ProofsRule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsRule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.3.4 #99 `rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_complex_integer_exponents`, `rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, n2, p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #99, `OSR.Rubi.rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[u_, m.], Power[Add[d_, Multiply[e., Power[v_, n_]]], q.], Power[Add[a_, Multiply[c., Power[v_, n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, c, d, e, m, n, p}, x], EqQ[n2, Multiply[2, n]], LinearPairQ[u, v, x], NeQ[v, x]}
result:     Star[Multiply[Power[u, m], Power[Multiply[Coefficient[v, x, 1], Power[v, m]], -1]], Subst[Int[Multiply[Power[x, m], Power[Add[d, Multiply[e, Power[x, n]]], q], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x], x, v]]
```
