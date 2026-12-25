# Chapter01.Section01_01_01_01.ProofsRule031FunctionRewriting: 1.1.1.1 (a+b x)^m

File: `OSR/Rubi/Chapter01/Section01_01_01_01/ProofsRule031FunctionRewriting.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 1.1.1.1 #32 `rubi01_01_01_01Rule032FunctionRewriting` (easy)

- Open: ℂ; ℝ not applicable, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi01_01_01_01Rule032FunctionRewriting_holds_complex_integer_exponents`, `rubi01_01_01_01Rule032FunctionRewriting_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a proof for integer exponents, with the rule's heads is complete.
- Result has 1 residual integral(s).
- Closest proved rule: 1.1.1.1 #31, `OSR.Rubi.rubi01_01_01_01Rule031FunctionRewriting_holds_real` in `OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRule031FunctionRewriting` (similarity 0.6).
- Finding: stated: transcribed mechanically by scripts/state_rubi_rules.py with core v2 constructs (docs/core-v2.md) from the vendored rule list.

```
pattern:    Int[Multiply[Complex[0, a_], Fx_], x_symbol]
conditions: {FreeQ[a, x], EqQ[Power[a, 2], 1]}
result:     Star[Complex[Identity[0], a], Int[Fx, x]]
```
