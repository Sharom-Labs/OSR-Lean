# Chapter04.Section04_01_10.ProofsRules001To027OfLinearPowerByReduction: 4.1.10 (c+d x)^m (a+b sin)^n

File: `OSR/Rubi/Chapter04/Section04_01_10/ProofsRules001To027OfLinearPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.10 #23 `rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_real_integer_exponents`, `rubi04_01_10Rule023LinearPowerTimesPowerOfLinearInSinRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: symbolic exponent (m): fully proved only under fractional_powers/1.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.10 #32, `OSR.Rubi.rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting_holds_complex` in `OSR.Rubi.Chapter04.Section04_01_10.ProofsExponentialForm` (similarity 0.81).
- Finding: independence: n is not in the source FreeQ list but must be free of x for the rule to apply; the transcription declares it independent.

```
pattern:    Int[Multiply[Power[Add[c., Multiply[d., x_]], m.], Power[Add[a_, Multiply[b., sin[Add[e., Multiply[f., x_]]]]], n.]], x_symbol]
conditions: {FreeQ[{a, b, c, d, e, f, m}, x], EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2]]], 0], IntegerQ[n], Or[GtQ[n, 0], IGtQ[m, 0]]}
result:     Star[Power[Multiply[2, a], n], Int[Multiply[Power[Add[c, Multiply[d, x]], m], Power[Sin[Add[Multiply[1, Power[2, -1], Add[e, Multiply[Pi, a, Power[Multiply[2, b], -1]]]], Multiply[f, x, Power[2, -1]]]], Multiply[2, n]]], x]]
```
