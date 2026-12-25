# Chapter01.Section01_01_02_03.ProofsRules055To056: 1.1.2.3 (a+b x^2)^p (c+d x^2)^q

File: `OSR/Rubi/Chapter01/Section01_01_02_03/ProofsRules055To056.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.3 #55 `rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.3 #55, `OSR.Rubi.rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules016To055` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]], Power[Sqrt[Add[c_, Multiply[d., Power[x_, 2]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d}, x], NegQ[Multiply[d, Power[c, -1]]], Not[GtQ[c, 0]]}
result:     Star[Multiply[Sqrt[Add[1, Multiply[d, Power[c, -1], Power[x, 2]]]], Power[Sqrt[Add[c, Multiply[d, Power[x, 2]]]], -1]], Int[Multiply[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], Power[Sqrt[Add[1, Multiply[d, Power[c, -1], Power[x, 2]]]], -1]], x]]
```
