# Chapter01.Section01_01_01_07.ProofsRules001To014AndVersion4_16Rules003To011ByReduction: 1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q

File: `OSR/Rubi/Chapter01/Section01_01_01_07/ProofsRules001To014AndVersion4_16Rules003To011ByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.1.7 #3 `rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_real_integer_exponents`, `rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 2 residual integral(s).
- Closest proved rule: 1.1.1.7 #12, `OSR.Rubi.rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_07.ProofsRules001To014AndVersion4_16Rules003To011ByReduction` (similarity 0.87).
- Finding: range: the statement has EqQ[Add[Multiply[2, A, d, f], Multiply[-1, B, Add[Multiply[d, e], Multiply[c, f]]]], 0], NeQ[b, 0], NeQ[B, 0], NeQ[d, 0], NeQ[f, 0], and NeQ[h, 0] in place of RUBI's tests (EqQ[Add[Multiply[2, A, d, f], Multiply[-1, B, Add[Multiply[d, e], Multiply[c, f…

```
pattern:    Int[Multiply[Sqrt[Add[a., Multiply[b., x_]]], Add[A., Multiply[B., x_]], Power[Multiply[Sqrt[Add[c., Multiply[d., x_]]], Sqrt[Add[e., Multiply[f., x_]]], Sqrt[Add[g., Multiply[h., x_]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, g, h, A, B}, x], EqQ[Add[Multiply[2, A, d, f], Multiply[-1, B, Add[Multiply[d, e], Multiply[c, f]]]], 0]}
result:     Add[Multiply[b, B, Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]], Power[Multiply[d, f, h, Sqrt[Add[a, Multiply[b, x]]]], -1]], Multiply[-1, Star[Multiply[B, Add[Multiply[b, g], Multiply[-1, a, h]], Power[Multiply[2, f, h], -1]], Int[Multiply[Sqrt[Add[e, Multiply[f, x]]], Power[Multiply[Sqrt[Add[a, Multiply[b, x]]], Sqrt[Add[c, Multiply[d, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1]], x]]], Star[Multiply[B, Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[b, g], Multiply[-1, a, h]], Power[Multiply[2, d, f, h], -1]], Int[Multiply[Sqrt[Add[c, Multiply[d, x]]], Power[Multiply[Power[Add[a, Multiply[b, x]], Multiply[3, Power[2, -1]]], Sqrt[Add[e, Multiply[f, x]]], Sqrt[Add[g, Multiply[h, x]]]], -1]], x]]]
```
