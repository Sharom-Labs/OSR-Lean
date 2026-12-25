# Chapter01.Section01_01_02_09.ProofsRules085To101ByRewriting: 1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_09/ProofsRules085To101ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.9 #101 `rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_complex_integer_exponents`, `rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.2.9 #101, `OSR.Rubi.rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingCorrected_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Sqrt[Add[c., Multiply[d., x_]]], Add[e., Multiply[f., x_]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NegQ[Multiply[b, Power[a, -1]]], Not[GtQ[a, 0]]}
result:     With[{Set[q, Rt[Multiply[-1, b, Power[a, -1]], 2]]}, Star[Multiply[Sqrt[Add[1, Multiply[b, Power[x, 2], Power[a, -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]]]], -1]], Int[Multiply[1, Power[Multiply[Add[e, Multiply[f, x]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[1, Multiply[-1, q, x]]], Sqrt[Add[1, Multiply[q, x]]]], -1]], x]]]
```
