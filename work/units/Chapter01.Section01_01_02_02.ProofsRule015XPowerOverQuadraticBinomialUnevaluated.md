# Chapter01.Section01_01_02_02.ProofsRule015XPowerOverQuadraticBinomialUnevaluated: 1.1.2.2 (c x)^m (a+b x^2)^p

File: `OSR/Rubi/Chapter01/Section01_01_02_02/ProofsRule015XPowerOverQuadraticBinomialUnevaluated.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.2.2 #1 `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.2.2 #2, `OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules002To024OfXPowerByReduction` (similarity 0.76).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[x_, Power[Add[a_, Multiply[b., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, Power[x, 2]]], x]], Power[Multiply[2, b], -1]]
```
