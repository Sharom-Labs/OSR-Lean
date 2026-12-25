# Chapter04.Section04_03_12.ProofsRules001To010InUnevaluated: 4.3.12 (d+e x)^m tan(a+b x+c x^2)^n

File: `OSR/Rubi/Chapter04/Section04_03_12/ProofsRules001To010InUnevaluated.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.3.12 #6 `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction` (easy)

- Open: ℝ; ℝ unproved, ℂ proved. Task: prove or refute.
- Theorems to add: `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction_holds_real_integer_exponents`, `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction_holds_real` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.12 #6, `OSR.Rubi.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_12.ProofsRule006LinearTimesCotOfQuadraticReduction` (similarity 1.0).
- Finding: The source conditions are transcribed.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Cot[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Add[Multiply[e, Log[Sin[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], Power[Multiply[2, c], -1]], Star[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[2, c], -1]], Int[Cot[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], x]]]
```

### 4.3.12 #5 `rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction_holds_real_integer_exponents`, `rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.3.12 #6, `OSR.Rubi.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_complex` in `OSR.Rubi.Chapter04.Section04_03_12.ProofsRule006LinearTimesCotOfQuadraticReduction` (similarity 0.91).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Add[d., Multiply[e., x_]], Tan[Add[a., Multiply[b., x_], Multiply[c., Power[x_, 2]]]]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e}, x], NeQ[Add[Multiply[2, c, d], Multiply[-1, b, e]], 0]}
result:     Add[Multiply[-1, e, Log[Cos[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]]], Power[Multiply[2, c], -1]], Star[Multiply[Add[Multiply[2, c, d], Multiply[-1, b, e]], Power[Multiply[2, c], -1]], Int[Tan[Add[a, Multiply[b, x], Multiply[c, Power[x, 2]]]], x]]]
```
