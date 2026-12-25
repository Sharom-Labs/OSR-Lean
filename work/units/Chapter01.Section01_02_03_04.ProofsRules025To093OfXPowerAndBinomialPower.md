# Chapter01.Section01_02_03_04.ProofsRules025To093OfXPowerAndBinomialPower: 1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p

File: `OSR/Rubi/Chapter01/Section01_02_03_04/ProofsRules025To093OfXPowerAndBinomialPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.2.3.4 #4 `rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, n2, p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #4, `OSR.Rubi.rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_04.ProofsAbsoluteValues` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Multiply[e., Power[x_, n_]], q_], Power[Add[a_, Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, c, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IntegerQ[m], GtQ[f, 0]], Not[IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]]}
result:     Star[Multiply[Power[f, m], Power[e, IntPart[q]], Power[Multiply[e, Power[x, n]], FracPart[q]], Power[Power[x, Multiply[n, FracPart[q]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[n, q]]], Power[Add[a, Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```

### 1.2.3.4 #3 `rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, n2, p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.3.4 #3, `OSR.Rubi.rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_02_03_04.ProofsAbsoluteValues` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[f., x_], m.], Power[Multiply[e., Power[x_, n_]], q_], Power[Add[a_, Multiply[b., Power[x_, n_]], Multiply[c., Power[x_, n2.]]], p.]], x_symbol]
conditions: {FreeQ[{a, b, c, e, f, m, n, p, q}, x], EqQ[n2, Multiply[2, n]], Or[IntegerQ[m], GtQ[f, 0]], Not[IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]]}
result:     Star[Multiply[Power[f, m], Power[e, IntPart[q]], Power[Multiply[e, Power[x, n]], FracPart[q]], Power[Power[x, Multiply[n, FracPart[q]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[n, q]]], Power[Add[a, Multiply[b, Power[x, n]], Multiply[c, Power[x, Multiply[2, n]]]], p]], x]]
```
