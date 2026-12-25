# Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules105To109OfTwoLinearPowersInUnevaluated: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsVersion4_16Rules105To109OfTwoLinearPowersInUnevaluated.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.4 #104 `rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion` (hard)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex_integer_exponents`, `rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (n, p): fully proved only under fractional_powers/1.
- Result has 2 residual integral(s).
- Closest proved rule: 1.2.1.4 #104, `OSR.Rubi.rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsFactorPower` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[g., x_], n.], Power[Add[a_, Multiply[c., Power[x_, 2]]], p_], Power[Add[d_, Multiply[e., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, c, d, e, g, n, p}, x], NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0], Not[IntegerQ[p]], Not[IntegersQ[n, Multiply[2, p]]]}
result:     Add[Multiply[d, Power[Multiply[g, x], n], Power[Power[x, n], -1], Int[Multiply[Power[x, n], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Add[Power[d, 2], Multiply[-1, Power[e, 2], Power[x, 2]]], -1]], x]], Multiply[-1, e, Power[Multiply[g, x], n], Power[Power[x, n], -1], Int[Multiply[Power[x, Add[n, 1]], Power[Add[a, Multiply[c, Power[x, 2]]], p], Power[Add[Power[d, 2], Multiply[-1, Power[e, 2], Power[x, 2]]], -1]], x]]]
```
