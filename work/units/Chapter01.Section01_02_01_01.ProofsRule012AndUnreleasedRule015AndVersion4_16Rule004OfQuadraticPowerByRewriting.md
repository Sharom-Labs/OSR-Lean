# Chapter01.Section01_02_01_01.ProofsRule012AndUnreleasedRule015AndVersion4_16Rule004OfQuadraticPowerByRewriting: 1.2.1.1 (a+b x+c x^2)^p

File: `OSR/Rubi/Chapter01/Section01_02_01_01/ProofsRule012AndUnreleasedRule015AndVersion4_16Rule004OfQuadraticPowerByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.2.1.1 #8 `rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm_holds_real_integer_exponents`, `rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.2.2 #1, `OSR.Rubi.rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRule015XPowerOverQuadraticBinomialUnevaluated` (similarity 0.85).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[Multiply[b., x_], Multiply[c., Power[x_, 2]]], -1]], x_symbol]
conditions: {FreeQ[{b, c}, x]}
result:     Add[Multiply[Log[x], Power[b, -1]], Multiply[-1, Log[RemoveContent[Add[b, Multiply[c, x]], x]], Power[b, -1]]]
```
