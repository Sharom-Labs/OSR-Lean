# Chapter04.Section04_01_02_03.ProofsRules001To024ByExpansion: 4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_02_03/ProofsRules001To024ByExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.2.3 #21 `rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting_holds_complex_integer_exponents`, `rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.2.3 #21, `OSR.Rubi.rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingNondegenerate_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules001To024ByExpansion` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]]], Sqrt[Add[c_, Multiply[d., sin[Add[e., Multiply[f., x_]]]]]], Power[sin[Add[e., Multiply[f., x_]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[a, Multiply[b, Sin[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Sin[Add[e, Multiply[f, x]]]]]], Power[Cos[Add[e, Multiply[f, x]]], -1]], Int[Cot[Add[e, Multiply[f, x]]], x]]
```
