# Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting: 1.1.1.1 (a+b x)^m

File: `OSR/Rubi/Chapter01/Section01_01_01_01/ProofsRules007To010ByRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

2 open rules, easiest first.
### 1.1.1.1 #3 `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.1.1 #7, `OSR.Rubi.rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Add[a_, Multiply[b., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     Multiply[Log[RemoveContent[Add[a, Multiply[b, x]], x]], Power[b, -1]]
```

### 1.1.1.1 #22 `rubi01_01_01_01Rule022OneOverLinearClosedForm` (easy)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_01Rule022OneOverLinearClosedForm_holds_real_integer_exponents`, `rubi01_01_01_01Rule022OneOverLinearClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Closest proved rule: 1.1.1.1 #7, `OSR.Rubi.rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules007To010ByRewriting` (similarity 0.68).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[c., Power[Add[a., Multiply[b., x_]], -1]], x_symbol]
conditions: {FreeQ[{a, b, c}, x]}
result:     Multiply[c, Log[RemoveContent[Add[a, Multiply[b, x]], x]], Power[b, -1]]
```
