# Chapter01.Section01_01_02_08.ProofsRules105To126OfLinearPower: 1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_08/ProofsRules105To126OfLinearPower.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.2.8 #121 `rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.8 #121, `OSR.Rubi.rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules048To121OfXPowerAndQuadraticBinomialPowerByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[x_, Sqrt[Add[c_, Multiply[d., x_]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[b, Power[a, -1]]], Not[GtQ[a, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], Int[Multiply[1, Power[Multiply[x, Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]]], -1]], x]]
```

### 1.1.2.8 #107 `rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.8 #107, `OSR.Rubi.rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNondegenerate_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules048To121OfXPowerAndQuadraticBinomialPowerByRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Multiply[e., x_]], Add[c_, Multiply[d., x_]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[a, 0]}
result:     Star[Multiply[1, Power[Sqrt[a], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Multiply[e, x]], Add[c, Multiply[d, x]], Sqrt[Add[1, Multiply[-1, Rt[Multiply[-1, b, Power[a, -1]], 2], x]]], Sqrt[Add[1, Multiply[Rt[Multiply[-1, b, Power[a, -1]], 2], x]]]], -1]], x]]
```
