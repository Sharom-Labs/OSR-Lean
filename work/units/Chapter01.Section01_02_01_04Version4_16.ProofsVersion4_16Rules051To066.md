# Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules051To066: 1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_04Version4_16/ProofsVersion4_16Rules051To066.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.1.4 #52 `rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.4 #52, `OSR.Rubi.rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules051To066` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f_, Multiply[g., x_]], n_], Power[Add[a., Multiply[c., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, c, d, e, f, g, m, n, p}, x], EqQ[Add[m, Multiply[-1, n]], 0], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], Or[IntegerQ[m], And[GtQ[d, 0], GtQ[f, 0]]]}
result:     Int[Multiply[Power[Add[Multiply[d, f], Multiply[e, g, Power[x, 2]]], m], Power[Add[a, Multiply[c, Power[x, 2]]], p]], x]
```

### 1.2.1.4 #51 `rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.1.4 #51, `OSR.Rubi.rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules051To066` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Power[Add[d_, Multiply[e., x_]], m_], Power[Add[f_, Multiply[g., x_]], n_], Power[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, m, n, p}, x], EqQ[Add[m, Multiply[-1, n]], 0], EqQ[Add[Multiply[e, f], Multiply[d, g]], 0], Or[IntegerQ[m], And[GtQ[d, 0], GtQ[f, 0]]]}
result:     Int[Multiply[Power[Add[Multiply[d, f], Multiply[e, g, Power[x, 2]]], m], Power[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]], p]], x]
```
