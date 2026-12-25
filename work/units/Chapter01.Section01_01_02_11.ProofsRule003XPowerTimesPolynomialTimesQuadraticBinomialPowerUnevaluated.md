# Chapter01.Section01_01_02_11.ProofsRule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated: 1.1.2.11 P(x) (c x)^m (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_11/ProofsRule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.11 #2 `rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents`, `rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, p): fully proved only with a proof for all exponents and the rule's heads.
- Closest proved rule: 1.1.3.7 #14, `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficients` (similarity 0.73).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[c., x_], m.], P2_, Power[Add[a_, Multiply[b., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, m, p}, x], PolyQ[P2, x, 2], NeQ[m, -1]}
result:     With[{Set[f, Coeff[P2, x, 0]], Set[g, Coeff[P2, x, 1]], Set[h, Coeff[P2, x, 2]]}, Condition[Multiply[h, Power[Multiply[c, x], Add[m, 1]], Power[Add[a, Multiply[b, Power[x, 2]]], Add[p, 1]], Power[Multiply[b, c, Add[m, Multiply[2, p], 3]], -1]], And[EqQ[g, 0], EqQ[Add[Multiply[a, h, Add[m, 1]], Multiply[-1, b, f, Add[m, Multiply[2, p], 3]]], 0]]]]
```
