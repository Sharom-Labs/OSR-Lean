# Chapter04.Section04_05_02_01.ProofsRules027To046: 4.5.2.1 (a+b sec)^m (c+d sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_02_01/ProofsRules027To046.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.2.1 #30 `rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting_holds_complex_integer_exponents`, `rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.5.2.1 #30, `OSR.Rubi.rubi04_05_02_01Rule030TwoSqrtsOfLinearInCscRewritingNondegenerate_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules027To046` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Sqrt[Add[a_, Multiply[b., csc[Add[e., Multiply[f., x_]]]]]], Sqrt[Add[c_, Multiply[d., csc[Add[e., Multiply[f., x_]]]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f}, x], NeQ[Add[Multiply[b, c], Multiply[-1, a, d]], 0], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], EqQ[Add[Power[c, 2], Multiply[-1, Power[d, 2]]], 0]}
result:     Star[Multiply[Sqrt[Add[a, Multiply[b, Csc[Add[e, Multiply[f, x]]]]]], Sqrt[Add[c, Multiply[d, Csc[Add[e, Multiply[f, x]]]]]], Power[Cot[Add[e, Multiply[f, x]]], -1]], Int[Cot[Add[e, Multiply[f, x]]], x]]
```
