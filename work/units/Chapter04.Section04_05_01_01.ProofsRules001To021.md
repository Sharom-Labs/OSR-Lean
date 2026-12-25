# Chapter04.Section04_05_01_01.ProofsRules001To021: 4.5.1.1 (a+b sec)^n

File: `OSR/Rubi/Chapter04/Section04_05_01_01/ProofsRules001To021.lean`. Claimed by: nobody (open).
Worked example: [CONTRIBUTING.md](https://github.com/Sharom-Labs/OSR-Lean/blob/main/CONTRIBUTING.md#worked-example-rubi-711-ab-arcsinhc-xn).

1 open rules, easiest first.
### 4.5.1.1 #4 `rubi04_05_01_01Rule004CscClosedForm` (easy)

- Open: ℂ; ℝ proved, ℂ unproved. Task: prove or refute.
- Theorems to add: `rubi04_05_01_01Rule004CscClosedForm_holds_complex_integer_exponents`, `rubi04_05_01_01Rule004CscClosedForm_holds_complex` (or `_integer_exponents`, `_not_holds_` forms; CONTRIBUTING.md, Names).
- Exponents: no symbolic exponent: a v1 proof is complete.
- Closest proved rule: 4.5.1.1 #4, `OSR.Rubi.rubi04_05_01_01Rule004CscClosedForm_holds_real_integer_exponents` in `OSR.Rubi.Chapter04.Section04_05_01_01.ProofsRules001To021` (similarity 1.0).
- Finding: complex: not proved; transc1#csc (csc z = 1/sin z) is interpreted over ℂ as in the CMP; no complex proof is given yet.

```
pattern:    Int[csc[Add[c., Multiply[d., x_]]], x_symbol]
conditions: {FreeQ[{c, d}, x]}
result:     Multiply[-1, Atanh[Cos[Add[c, Multiply[d, x]]]], Power[d, -1]]
```
