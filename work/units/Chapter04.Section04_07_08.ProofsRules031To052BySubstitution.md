# Chapter04.Section04_07_08.ProofsRules031To052BySubstitution: 4.7.8 u trig(a+b log(c x^n))^p

File: `OSR/Rubi/Chapter04/Section04_07_08/ProofsRules031To052BySubstitution.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 4.7.8 #50 `rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_complex_integer_exponents`, `rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.8 #50, `OSR.Rubi.rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_07_08.ProofsRules031To052BySubstitution` (similarity 1.0).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Cos[Multiply[a., x_, Log[Multiply[b., x_]]]], Log[Multiply[b., x_]]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Add[Multiply[Sin[Multiply[a, x, Log[Multiply[b, x]]]], Power[a, -1]], Multiply[-1, Int[Cos[Multiply[a, x, Log[Multiply[b, x]]]], x]]]
```

### 4.7.8 #49 `rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_complex_integer_exponents`, `rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.7.8 #49, `OSR.Rubi.rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_07_08.ProofsRules031To052BySubstitution` (similarity 1.0).
- Finding: residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.

```
pattern:    Int[Multiply[Sin[Multiply[a., x_, Log[Multiply[b., x_]]]], Log[Multiply[b., x_]]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Add[Multiply[-1, Cos[Multiply[a, x, Log[Multiply[b, x]]]], Power[a, -1]], Multiply[-1, Int[Sin[Multiply[a, x, Log[Multiply[b, x]]]], x]]]
```
