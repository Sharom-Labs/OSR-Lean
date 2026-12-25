# Chapter01.Section01_02_02_03.ProofsRules110To114AndUnreleasedRule092AndVersion4_16Rules007To042: 1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_03/ProofsRules110To114AndUnreleasedRule092AndVersion4_16Rules007To042.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.3 #92 `rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.3 #92, `OSR.Rubi.rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules110To114AndUnreleasedRule092AndVersion4_16Rules007To042` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Multiply[Add[d_, Multiply[e., Power[x_, 2]]], Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], GtQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], LtQ[c, 0]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Multiply[2, Sqrt[Multiply[-1, c]], Int[Multiply[1, Power[Multiply[Add[d, Multiply[e, Power[x, 2]]], Sqrt[Add[b, q, Multiply[2, c, Power[x, 2]]]], Sqrt[Add[Multiply[-1, b], q, Multiply[-1, 2, c, Power[x, 2]]]]], -1]], x]]]
```
