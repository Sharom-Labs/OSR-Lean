# Chapter01.Section01_01_03_01.ProofsRule014OneOverBinomialExpansion: 1.1.3.1 (a+b x^n)^p

File: `OSR/Rubi/Chapter01/Section01_01_03_01/ProofsRule014OneOverBinomialExpansion.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.3.1 #28 `rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm` (hard)

- Open: ℝ, ℂ; ℝ unproved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm_holds_real_integer_exponents`, `rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm_holds_complex_integer_exponents` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has special functions EllipticF.
- Closest proved rule: 1.1.3.1 #19, `OSR.Rubi.rubi01_01_03_01Rule019OneOverSqrtCubicBinomialClosedForm_holds_real` in `OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules019To022OfSqrtCubicBinomialInClosedForm` (similarity 0.84).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[1, Power[Sqrt[Add[a_, Multiply[b., Power[x_, 6]]]], -1]], x_symbol]
conditions: {FreeQ[{a, b}, x]}
result:     With[{Set[r, Numer[Rt[Multiply[b, Power[a, -1]], 3]]], Set[s, Denom[Rt[Multiply[b, Power[a, -1]], 3]]]}, Multiply[x, Add[s, Multiply[r, Power[x, 2]]], Sqrt[Multiply[Add[Power[s, 2], Multiply[-1, r, s, Power[x, 2]], Multiply[Power[r, 2], Power[x, 4]]], Power[Power[Add[s, Multiply[Add[1, Sqrt[3]], r, Power[x, 2]]], 2], -1]]], Power[Multiply[2, Power[3, Multiply[1, Power[4, -1]]], s, Sqrt[Add[a, Multiply[b, Power[x, 6]]]], Sqrt[Multiply[r, Power[x, 2], Add[s, Multiply[r, Power[x, 2]]], Power[Power[Add[s, Multiply[Add[1, Sqrt[3]], r, Power[x, 2]]], 2], -1]]]], -1], EllipticF[Acos[Multiply[Add[s, Multiply[Add[1, Multiply[-1, Sqrt[3]]], r, Power[x, 2]]], Power[Add[s, Multiply[Add[1, Sqrt[3]], r, Power[x, 2]]], -1]]], Multiply[Add[2, Sqrt[3]], Power[4, -1]]]]]
```
