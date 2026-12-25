# Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004: 1.2.2.1 (a+b x^2+c x^4)^p

File: `OSR/Rubi/Chapter01/Section01_02_02_01/ProofsRules029To033AndVersion4_16Rules003To004.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.2.1 #42 `rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting` (medium)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting_holds_complex_integer_exponents`, `rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.2.2.1 #42, `OSR.Rubi.rubi01_02_02_01Rule042OneOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004` (similarity 1.0).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 2]], Multiply[c., Power[x_, 4]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x], NeQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0], NegQ[Multiply[c, Power[a, -1]]]}
result:     With[{Set[q, Rt[Add[Power[b, 2], Multiply[-1, 4, a, c]], 2]]}, Star[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]], Power[Sqrt[Add[a, Multiply[b, Power[x, 2]], Multiply[c, Power[x, 4]]]], -1]], Int[Multiply[1, Power[Multiply[Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, Multiply[-1, q]], -1]]]], Sqrt[Add[1, Multiply[2, c, Power[x, 2], Power[Add[b, q], -1]]]]], -1]], x]]]
```
