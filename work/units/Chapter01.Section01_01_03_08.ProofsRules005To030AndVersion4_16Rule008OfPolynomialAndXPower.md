# Chapter01.Section01_01_03_08.ProofsRules005To030AndVersion4_16Rule008OfPolynomialAndXPower: 1.1.3.8 P(x) (c x)^m (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_08/ProofsRules005To030AndVersion4_16Rule008OfPolynomialAndXPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.3.8 #11 `rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real_integer_exponents`, `rubi01_01_03_08Rule011XSquaredTimesPolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.3.7 #14, `OSR.Rubi.rubi01_01_03_07Rule014PolynomialOverCubicBinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialCoefficients` (similarity 0.67).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, 2], P4_, Power[Power[Add[a_, Multiply[b., Power[x_, 4]]], Multiply[3, Power[2, -1]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x], PolyQ[P4, x, 4], EqQ[Coeff[P4, x, 2], 0], EqQ[Coeff[P4, x, 3], 0]}
result:     With[{Set[e, Coeff[P4, x, 0]], Set[f, Coeff[P4, x, 1]], Set[h, Coeff[P4, x, 4]]}, Condition[Multiply[-1, Add[f, Multiply[-1, 2, h, Power[x, 3]]], Power[Multiply[2, b, Sqrt[Add[a, Multiply[b, Power[x, 4]]]]], -1]], EqQ[Add[Multiply[b, e], Multiply[-1, 3, a, h]], 0]]]
```

### 1.1.3.8 #8 `rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction` (medium)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction_holds_real_integer_exponents`, `rubi01_01_03_08Rule008XPowerTimesPolynomialTimesBinomialPowerReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.7 #7, `OSR.Rubi.rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_07.ProofsPolynomialDerivative` (similarity 0.8).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[x_, m.], Pq_, Power[Add[a_, Multiply[b., Power[x_, n_]]], p_]], x_symbol]
conditions: {FreeQ[{a, b, m, n}, x], PolyQ[Pq, x], EqQ[Add[m, Multiply[-1, n], 1], 0], LtQ[p, -1]}
result:     Add[Multiply[Pq, Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]], Power[Multiply[b, n, Add[p, 1]], -1]], Multiply[-1, Star[Multiply[1, Power[Multiply[b, n, Add[p, 1]], -1]], Int[Multiply[D[Pq, x], Power[Add[a, Multiply[b, Power[x, n]]], Add[p, 1]]], x]]]]
```
