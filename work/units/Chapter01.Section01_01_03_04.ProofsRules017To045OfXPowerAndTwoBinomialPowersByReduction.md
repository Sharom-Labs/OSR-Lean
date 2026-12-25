# Chapter01.Section01_01_03_04.ProofsRules017To045OfXPowerAndTwoBinomialPowersByReduction: 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q

File: `OSR/Rubi/Chapter01/Section01_01_03_04/ProofsRules017To045OfXPowerAndTwoBinomialPowersByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.4 #2 `rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting_holds_complex_integer_exponents`, `rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m, n, p, q): fully proved only with a proof for all exponents and the rule's heads.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.3.4 #2, `OSR.Rubi.rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_04.ProofsAbsoluteValues` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Power[Multiply[e., x_], m.], Power[Multiply[b., Power[x_, n.]], p_], Power[Add[c_, Multiply[d., Power[x_, n_]]], q.]], x_symbol]
conditions: {FreeQ[{b, c, d, e, m, n, p, q}, x], Or[IntegerQ[m], GtQ[e, 0]], Not[IntegerQ[Simplify[Multiply[Add[m, 1], Power[n, -1]]]]]}
result:     Star[Multiply[Power[e, m], Power[b, IntPart[p]], Power[Multiply[b, Power[x, n]], FracPart[p]], Power[Power[x, Multiply[n, FracPart[p]]], -1]], Int[Multiply[Power[x, Add[m, Multiply[n, p]]], Power[Add[c, Multiply[d, Power[x, n]]], q]], x]]
```
