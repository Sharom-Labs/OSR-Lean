# Chapter04.Section04_01_00_01.ProofsRules002To028OfSinPowerByReduction: 4.1.0.1 (a sin)^m (b trg)^n

File: `OSR/Rubi/Chapter04/Section04_01_00_01/ProofsRules002To028OfSinPowerByReduction.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.1.0.1 #11 `rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting_holds_real_integer_exponents`, `rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 4.1.0.1 #12, `OSR.Rubi.rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm_holds_real` in `OSR.Rubi.Chapter04.Section04_01_00_01.ProofsAbsoluteSine` (similarity 0.94).
- Finding: complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals; no complex proof is given yet.

```
pattern:    Int[Multiply[Sqrt[Multiply[a., sin[Add[e., Multiply[f., x_]]]]], Sqrt[Multiply[b., cos[Add[e., Multiply[f., x_]]]]]], x_symbol]
conditions: {FreeQ[{a, b, e, f}, x]}
result:     Star[Multiply[Sqrt[Multiply[a, Sin[Add[e, Multiply[f, x]]]]], Sqrt[Multiply[b, Cos[Add[e, Multiply[f, x]]]]], Power[Sqrt[Sin[Add[Multiply[2, e], Multiply[2, f, x]]]], -1]], Int[Sqrt[Sin[Add[Multiply[2, e], Multiply[2, f, x]]]], x]]
```
